# Verified VeritasDB Enclave-Cached MHT-Compressed High-Throughput KV Integrity in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-veritasdb/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-veritasdb/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *VeritasDB: High Throughput Key-Value Store with Integrity* by Rohit Sinha and Mihai Christodorescu (IACR Cryptology ePrint Archive, Report 2018/251, 2018), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **VeritasDB** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **`4×` Metadata Compression via Secret-Keyed `64`-Bit Counter-MAC Trees (`CounterMACMerkleCompression.lean`)**: Proves parent-stored monotonic version counter `ctr_{parent} == ctr_{child}` + `MAC_K(id, ctr_{child}, data)` rejects any stale child state (`ctr_{stale} < ctr_{parent}`) while using `8`-byte counters per fanout pointer instead of `32`-byte SHA-256 digests (`4×` higher B-tree fanout in SGX EPC!).
- **EPC Top-Tree Pinning Depth Truncation (`EnclaveTopTreePinning.lean`)**: Proves pinning `8,388,608` (`64 MB / 8 B`) top-tree version counters inside SGX EPC reduces untrusted host tree walks from `H` levels down to `H - H_{pin}` (`often just 1 leaf verify!`).
- **Strict Contiguous `nextKey`-Chain Range Completeness Theorem (`NextKeyRangeCompleteness.lean`)**: Proves that if adjacent authenticated pairs `(k_i, k_{i+1})` satisfy `(∀ k ∈ DB, ¬(k_i < k ∧ k < k_{i+1}))`, then a verified chain `k_0 → k_1 → ... → k_m` cannot omit any existing database key `k* ∈ (k_0, k_m)`!
- **Phantom Record Omission Without `nextKey` Links & Un-Countered GMAC Rollback Counterexamples (`VeritasDBSoundnessExtractor.lean`)**: Machine-checks how deleting middle key `20` from `[10, 20, 30]` passes per-record MAC checks when `nextKey` is omitted (`but breaks `10.nextKey == 20 ≠ 30` deterministically in VeritasDB!`), and how valid historical GMAC ciphertexts replay unless bound to parent-pinned monotonic `ctr`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| VeritasDB's ePrint 2018/251 core cryptographic optimization (`shrinking Merkle B+-tree metadata overhead by 4× and hashing latency by 5× over standard SHA-256 Merkle trees!`!): because the VeritasDB proxy runs inside a **hardware SGX Enclave holding a secret AES-GCM/GMAC key `K_{enc}`** (`unlike public blockchain Merkle trees where the verifier holds NO secret key!`), parent nodes do NOT need `256`-bit collision-resistant SHA-256 hashes of children — each parent stores only a **monotonic `64`-bit child version counter `ctr_c`** while the child carries an `AES-GMAC_{K_{enc}}(node_id, ctr_c, payload)` tag!! | `monotonic_counter_increment_strictly_invalidates_all_historical_gmac_blocks`, `after_write_successor`, `historical_gmac_block_rejected_after_increment`, `four_fold_pointer_metadata_compression_64bit_counter_vs_256bit_sha256`, `secret_128bit_gmac_key_defeats_64bit_offline_birthday_collision_bound` | [`CounterMACMerkleCompression.lean`](VerifiedVeritasDB/CounterMACMerkleCompression.lean) |
| Pinning the top `H_{pin}` levels of the counter-tree inside trusted SGX EPC RAM (`e.g. 64 MB of pinned `64`-bit counters covers `8,000,000` tree nodes!`), truncating untrusted DRAM counter-fetch depth from `log_B N` down to just **`1` or `2` uncached bottom levels** and eliminating root-level write contention! | `pinning_H_minus_1_internal_levels_reduces_untrusted_io_to_single_leaf_verify`, `fanout_64_three_pinned_levels_cover_over_260k_internal_nodes_and_16m_leaves`, `eliminating_untrusted_root_io_removes_disk_merkle_amplification`, `subtree_sharded_epc_locks_allow_64_way_parallel_enclave_threads`, `monotonic_depth_reduction`, `untrusted_fetches_eq_height_minus_pin` | [`EnclaveTopTreePinning.lean`](VerifiedVeritasDB/EnclaveTopTreePinning.lean) |
| VeritasDB's authenticated `RANGE(k_{low}, k_{high})` query soundness (`preventing a malicious host DBMS from silently omitting records inside [k_{low}, k_{high}]`!): linking adjacent sorted keys `(k_i, nextKey := k_{i+1})` inside each authenticated leaf/record MAC so a contiguous chain `k_0 < k_1 < ... < k_m` with `k_0 ≤ k_{low}` and `k_{high} < k_m` mathematically proves **ZERO keys in `[k_{low}, k_{high}]` were dropped**! | `single_authenticated_gap_link_proves_empty_range_query_completeness`, `two_link_contiguous_chain_proves_zero_omitted_middle_keys`, `inductive_contiguous_chain_completeness`, `inserting_new_key_kMid_splits_gap_into_two_adjacent_valid_gaps`, `point_miss_proof_is_special_case_qLow_eq_qHigh` | [`NextKeyRangeCompleteness.lean`](VerifiedVeritasDB/NextKeyRangeCompleteness.lean) |
| TWO critical ePrint 2018/251 counterexamples: (1) **Record-Level MACs Without `nextKey` Chaining (`Malicious Untrusted Host Deletes `k_2 = 'Bob_Debt'` From `RANGE('A', 'Z')` and Returns Valid Individual MACs on `'Alice'` and `'Charlie'` — Passing Naive Verification Undetected!!`)**, and (2) **Child Rollback Attack When Parent Fails to Increment/Check Child Version Counter `ctr_c` (`Replaying Old Valid `AES-GMAC(node_id, ctr_old, old_balance)`!)**! | `omitting_next_key_links_allows_malicious_host_to_delete_middle_record_20_undetected`, `omitting_parent_version_counter_allows_host_to_replay_old_valid_gmac_ciphertext`, `splicing_key_7_gmac_onto_key_8_slot_caught_by_node_id_binding`, `full_sha256_merkle_tree_overflows_epc_4x_sooner_than_veritasdb_counters` | [`VeritasDBSoundnessExtractor.lean`](VerifiedVeritasDB/VeritasDBSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Public Blockchains Need `256`-Bit SHA-256 Merkle Hashes (`Birthday Bound 2^{128}`), Whereas SGX Enclaves Need Only `64`-Bit Version Counters + Keyed AES-GMAC! ([`CounterMACMerkleCompression.lean`](VerifiedVeritasDB/CounterMACMerkleCompression.lean))**:
   - **Open Problem During Verification**: In a keyless public Merkle tree, shrinking child hashes to `64` bits is completely insecure (`an offline attacker finds a `2^{32}` birthday collision in seconds!`). How can VeritasDB safely shrink parent pointers from `256` bits to `64` bits (`4×` smaller)?
   - **Our Solution**: VeritasDB's `64`-bit integer in the parent node is **NOT a hash** — it is a **plaintext monotonic version counter `ctr ∈ [0, 2^{64})`**! Authenticity comes from a `128`-bit **secret-keyed `AES-GMAC_K(nodeId, ctr, data)`** stored with the child block in untrusted disk (`where K is sealed inside the SGX CPU and NEVER known to the attacker, defeating offline birthday search completely!`). Because `64` bits is `4×` narrower than `256` bits, SGX fits **`4×` more tree nodes inside its tiny `93 MB` hardware EPC cache**!
2. **Stopping Malicious `SELECT ... WHERE` Omission Attacks via Authenticated `(key, nextKey)` Gap Links ([`NextKeyRangeCompleteness.lean`](VerifiedVeritasDB/NextKeyRangeCompleteness.lean))**:
   - **Open Problem During Verification**: Encrypting and MACing every `(key, value)` row individually stops value tampering, **but does NOT stop the untrusted host DB from pretending a row doesn't exist** (`returning empty set` or dropping `1` embarrassing audit row from a range scan)!
   - **Our Solution**: Binding `nextKey` into each sorted record's MAC (`(10, next=20)`, `(20, next=30)`) forces any continuous chain from `10` to `30` to include `20` (`since 10's authenticated nextKey is 20, not 30`)!

## Scope

This repository mechanizes VeritasDB's `64`-bit monotonic counter-MAC parent-child freshness invariant, `4×` SGX EPC node-pinning capacity gain, contiguous `(k_i, nextKey)` range-completeness soundness, and middle-record deletion / counterless-GMAC replay counterexamples.

## Axiom Audit

[`VerifiedVeritasDB/Audit/Axioms.lean`](VerifiedVeritasDB/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedVeritasDB/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_veritasdb,
  author       = {Xu, Hao},
  title        = {{Verified VeritasDB}: A {Lean~4} Formalization of Trusted-Enclave Upper-Merkle-Tree Caching Truncating Verification Depth From log_B(N) to Sub-EPC Tail Leaves, Compact 64-Bit Counter-MAC Node Integrity Versus 256-Bit SHA-256 Collision Hashes, Range-Query Next-Key Gap Completeness Proofs, and Omitted-Next-Key Phantom-Deletion Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-veritasdb}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *VeritasDB: High Throughput Key-Value Store with Integrity* by Rohit Sinha and Mihai Christodorescu (IACR Cryptology ePrint Archive, Report 2018/251, 2018). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.

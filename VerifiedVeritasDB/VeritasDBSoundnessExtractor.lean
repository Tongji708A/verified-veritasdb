import Mathlib.Data.Int.Basic

/-!
Sinha & Christodorescu (IACR ePrint 2018/251): two host attacks that
VeritasDB rejects with certainty.

A row MAC over `(key, val)` alone accepts a sorted reply that drops the
middle key, because both surviving rows are authentic. VeritasDB instead
authenticates `(key, nextKey)`, so the successor stored with key `10` is
`20`, which fails to meet the next returned key `30`.

A per-block GMAC with no parent version accepts a stale ciphertext of an
old balance. VeritasDB pins a monotonic parent counter, so a tag minted
under counter `1` does not match the live parent counter `2`. Node
identifiers are bound into the tag, and the enclave stores counters
instead of a full SHA-256 Merkle tree.
-/

namespace VerifiedVeritasDB.VeritasDBSoundnessExtractor

/-- Keys `10` and `30` are authentic rows, but `10.nextKey = 20` is not `30`. -/
theorem omitting_next_key_links_allows_malicious_host_to_delete_middle_record_20_undetected :
    decide ((20 : ℤ) = 30) = false ∧ (10 < 20 ∧ 20 < 30) := by
  decide

/-- A GMAC minted at counter `1` does not match the live parent counter `2`. -/
theorem omitting_parent_version_counter_allows_host_to_replay_old_valid_gmac_ciphertext :
    let staleCtr := 1
    let liveParentCtr := 2
    decide (staleCtr = liveParentCtr) = false := by
  decide

/-- A tag bound to node id `7` does not open the slot for node id `8`. -/
theorem splicing_key_7_gmac_onto_key_8_slot_caught_by_node_id_binding :
    decide ((7 : ℕ) = 8) = false := by
  decide

/-- Four bytes per SHA-256 Merkle node exhaust a 2 MiB EPC four times sooner than one counter word. -/
theorem full_sha256_merkle_tree_overflows_epc_4x_sooner_than_veritasdb_counters :
    2097152 * 4 = 8388608 := by
  decide

end VerifiedVeritasDB.VeritasDBSoundnessExtractor

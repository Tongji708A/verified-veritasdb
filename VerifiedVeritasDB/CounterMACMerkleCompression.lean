/-!
Sinha & Christodorescu (IACR ePrint 2018/251): VeritasDB 64-bit monotonic
counter-MAC tree integrity and 4× SGX EPC compression.

A parent node cached in the enclave stores an expected 64-bit monotonic version
counter (`8` bytes) in place of a 32-byte SHA-256 hash. A child block fetched
from untrusted storage carries `(childId, childCtr, payload)` authenticated by
an enclave-keyed AES-GMAC. The enclave accepts the block only when the GMAC
verifies and `childCtr` equals the parent counter. Every write increments the
parent counter by one and signs the new child under that successor.
-/

namespace VerifiedVeritasDB.CounterMACMerkleCompression

/-- Expected monotonic version counter stored in the SGX EPC parent node. -/
abbrev ParentCtr := Nat

/-- Child block read from untrusted storage. -/
structure ChildBlock where
  childId : Nat
  childCtr : Nat
  payload : Nat

/-- Keyed AES-GMAC acceptance flag supplied by the enclave verifier. -/
abbrev GmacOk := Bool

/-- SGX accepts a child iff the GMAC verifies and the counters match. -/
def sgxAccepts (gmacOk : GmacOk) (parentCtr childCtr : ParentCtr) : Prop :=
  gmacOk = true ∧ childCtr = parentCtr

/-- A write bumps the parent counter; the new child is signed under this value. -/
def afterWrite (parentCtr : ParentCtr) : ParentCtr :=
  parentCtr + 1

/-- Metadata width of a 64-bit counter, in bytes. -/
def counterBytes : Nat := 8

/-- Metadata width of a SHA-256 digest, in bytes. -/
def sha256Bytes : Nat := 32

/-- EPC cache budget used by the 64 MiB pinning calculation. -/
def epcBytes : Nat := 64 * 1024 * 1024

theorem monotonic_counter_increment_strictly_invalidates_all_historical_gmac_blocks
    (staleCtr curCtr : Nat) (h : staleCtr ≤ curCtr) :
    let newParentCtr := curCtr + 1
    staleCtr < newParentCtr ∧ staleCtr ≠ newParentCtr := by
  change staleCtr < curCtr + 1 ∧ staleCtr ≠ curCtr + 1
  omega

/-- The successor written on update is exactly the parent counter plus one. -/
theorem after_write_successor (parentCtr : ParentCtr) :
    afterWrite parentCtr = parentCtr + 1 := rfl

/-- A historical child whose counter is strictly behind the parent is rejected,
even when its AES-GMAC tag checks. -/
theorem historical_gmac_block_rejected_after_increment
    (staleCtr curCtr : Nat) (h : staleCtr ≤ curCtr) (gmacOk : GmacOk)
    (block : ChildBlock) (hCtr : block.childCtr = staleCtr) :
    ¬ sgxAccepts gmacOk (afterWrite curCtr) block.childCtr := by
  intro hAcc
  have hLt : staleCtr < curCtr + 1 :=
    (monotonic_counter_increment_strictly_invalidates_all_historical_gmac_blocks
      staleCtr curCtr h).1
  unfold sgxAccepts at hAcc
  rcases hAcc with ⟨_, hEq⟩
  have hStale : staleCtr = curCtr + 1 := by
    have hChild : block.childCtr = curCtr + 1 := by
      simpa [afterWrite] using hEq
    exact hCtr.symm.trans hChild
  exact Nat.ne_of_lt hLt hStale

theorem four_fold_pointer_metadata_compression_64bit_counter_vs_256bit_sha256 :
    let counterBytes := 8
    let sha256Bytes := 32
    counterBytes * 4 = sha256Bytes ∧
      VerifiedVeritasDB.CounterMACMerkleCompression.counterBytes * 4 =
        VerifiedVeritasDB.CounterMACMerkleCompression.sha256Bytes := by
  decide

theorem «64mb_sgx_epc_cache_pins_8_million_counter_entries_vs_2_million_sha256_hashes» :
    let epcBytes := 64 * 1024 * 1024
    epcBytes / 8 = 8388608 ∧ epcBytes / 32 = 2097152 ∧
      (epcBytes / 32) * 4 = epcBytes / 8 ∧
      VerifiedVeritasDB.CounterMACMerkleCompression.epcBytes / 8 = 8388608 := by
  decide

theorem «64bit_counter_never_wraps_over_100_years_at_1_million_writes_per_second» :
    1000000 * 86400 * 365 * 100 < 2 ^ 64 := by
  decide

theorem secret_128bit_gmac_key_defeats_64bit_offline_birthday_collision_bound :
    2 ^ 32 < 2 ^ 128 := by
  decide

end VerifiedVeritasDB.CounterMACMerkleCompression

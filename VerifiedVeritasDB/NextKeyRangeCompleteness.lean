import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic

/-!
Sinha & Christodorescu (IACR ePrint 2018/251): VeritasDB authenticated
`(key, nextKey)` gap-free range-query completeness.

Each authenticated record `(k, v, nextK)` in the sorted key set (sentinels
`-∞` and `+∞` included) stores the successor key. A single verified link
proves that the open interval `(k, nextK)` contains no database key, so an
untrusted host cannot hide a matching record inside a query that sits
strictly inside that gap.
-/

namespace VerifiedVeritasDB.NextKeyRangeCompleteness

/-- Gap-free successor invariant: nothing in `DB` lies strictly between `k` and `nextK`. -/
def noKeyBetween (DB : Finset ℤ) (k nextK : ℤ) : Prop :=
  k < nextK ∧ ∀ x ∈ DB, ¬(k < x ∧ x < nextK)

/-- A contiguous authenticated successor chain. Empty and singleton chains are vacuously covered. -/
def chainCovers : List ℤ → Finset ℤ → Prop
  | [], _ => True
  | [_], _ => True
  | a :: b :: rest, DB => noKeyBetween DB a b ∧ chainCovers (b :: rest) DB

/-- One authenticated `(kLeft, nextRight)` link proves a query range nested inside the gap is empty. -/
theorem single_authenticated_gap_link_proves_empty_range_query_completeness
    (DB : Finset ℤ) (kLeft nextRight qLow qHigh : ℤ)
    (hgap : noKeyBetween DB kLeft nextRight)
    (hqL : kLeft < qLow) (hqH : qHigh < nextRight) :
    ∀ x ∈ DB, ¬(qLow ≤ x ∧ x ≤ qHigh) := by
  intro x hx ⟨h1, h2⟩
  exact hgap.2 x hx ⟨by omega, by omega⟩

/-- Two adjacent authenticated links force every database key in `(k0, k2)` to be exactly `k1`. -/
theorem two_link_contiguous_chain_proves_zero_omitted_middle_keys
    (DB : Finset ℤ) (k0 k1 k2 : ℤ)
    (hg01 : noKeyBetween DB k0 k1) (hg12 : noKeyBetween DB k1 k2)
    (x : ℤ) (hx : x ∈ DB) (hbounds : k0 < x ∧ x < k2) :
    x = k1 := by
  by_cases hx1 : x = k1
  · exact hx1
  · rcases lt_trichotomy x k1 with hlt | heq | hgt
    · exact False.elim (hg01.2 x hx ⟨hbounds.1, hlt⟩)
    · exact heq
    · exact False.elim (hg12.2 x hx ⟨hgt, hbounds.2⟩)

/-- The concrete chain `10 → 20 → 30` covers the key set `{10, 20, 30}`. -/
theorem inductive_contiguous_chain_completeness :
    chainCovers [10, 20, 30] ({10, 20, 30} : Finset ℤ) := by
  dsimp [chainCovers, noKeyBetween]
  decide

/-- Inserting `kMid` into a verified gap replaces that gap by two adjacent verified gaps. -/
theorem inserting_new_key_kMid_splits_gap_into_two_adjacent_valid_gaps
    (DB : Finset ℤ) (kL kMid kR : ℤ)
    (h : noKeyBetween DB kL kR)
    (hbounds : kL < kMid ∧ kMid < kR) :
    noKeyBetween (insert kMid DB) kL kMid ∧
      noKeyBetween (insert kMid DB) kMid kR := by
  unfold noKeyBetween at *
  constructor <;> refine ⟨by omega, ?_⟩ <;>
    intro x hx hxb <;>
    rcases Finset.mem_insert.mp hx with rfl | hmem
  · omega
  · exact h.2 x hmem ⟨by omega, by omega⟩
  · omega
  · exact h.2 x hmem ⟨by omega, by omega⟩

/-- A point lookup miss is the empty range query with `qLow = qHigh = q`. -/
theorem point_miss_proof_is_special_case_qLow_eq_qHigh
    (DB : Finset ℤ) (kL kR q : ℤ)
    (h : noKeyBetween DB kL kR)
    (hbounds : kL < q ∧ q < kR) :
    q ∉ DB := by
  intro hq
  exact h.2 q hq hbounds

end VerifiedVeritasDB.NextKeyRangeCompleteness

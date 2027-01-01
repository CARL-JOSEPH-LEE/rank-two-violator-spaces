module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Violators

@[expose] public section

/-! Gärtner et al., §3.1, pp. 9–10. See also Brandt and Harrenstein, Example 1.
    The latter gives the corresponding choice on nonempty sets. -/
namespace ThreePoints
open Finset IntervalPriorityApplication

abbrev Face := Finset (Fin 3)

def pick (S : Face) : Face :=
  if S = {0, 1} then {0} else if S = {1, 2} then {1} else
  if S = {0, 2} then {2} else S

def v (S : Face) : Face :=
  if pick S = {0} then {2} else if pick S = {1} then {0} else
  if pick S = {2} then {1} else univ \ S

set_option maxHeartbeats 800000 in
theorem laws :
    (∀ S : Face, pick S ⊆ S ∧ (pick S).card ≤ 3 ∧ Disjoint S (v S)) ∧
    (∀ S T : Face, S ⊆ T → Disjoint T (v S) → v S = v T) ∧
    (∀ S T : Face, v T = v S ↔ pick S ⊆ T ∧ Disjoint T (v S)) ∧
    (∀ S T : Face, pick T = pick S ↔ v T = v S) ∧ pick univ = univ := by
  decide +kernel

theorem unique (S : Face) : ∃! e, Basis v S e := by
  obtain ⟨c, _, f, _⟩ := laws
  have eq := (f S (pick S)).mpr
    ⟨Subset.refl _, (c S).2.2.mono_left (c S).1⟩
  refine ⟨pick S, ⟨(c S).1, eq, ?_⟩, ?_⟩
  · exact fun t ht e => Subset.antisymm ht ((f S t).mp (e.trans eq)).1
  · intro b hb
    exact (hb.2.2 _ ((f S b).mp hb.2.1).1 (eq.trans hb.2.1.symm)).symm

theorem cycle :
    Disjoint ({0} : Face) (v {2}) ∧ Disjoint ({2} : Face) (v {1}) ∧
    Disjoint ({1} : Face) (v {0}) ∧ v {0} ≠ v {2} := by
  decide +kernel

theorem boundary_cycle :
    ¬ ∃ p : Face → ℕ, ∀ S T : Face, S ≠ univ → T ⊆ S → pick S ≠ T → p (pick S) < p T := by
  rintro ⟨p, h⟩
  have h₀ := h {0, 1} {1} (by decide) (by decide) (by decide)
  rw [show pick {0, 1} = {0} by decide] at h₀
  have h₁ := h {1, 2} {2} (by decide) (by decide) (by decide)
  rw [show pick {1, 2} = {1} by decide] at h₁
  have h₂ := h {0, 2} {0} (by decide) (by decide) (by decide)
  rw [show pick {0, 2} = {2} by decide] at h₂
  exact (lt_trans h₀ h₁).not_ge h₂.le

theorem no_priority :
    ¬ ∃ p : Face → ℕ, ∀ S T : Face, T ⊆ S → pick S ≠ T → p (pick S) < p T := by
  rintro ⟨p, hp⟩
  exact boundary_cycle ⟨p, fun S T _ => hp S T⟩

/- Both assignments on the boundary have interval fibers of rank at most two.
   The identity admits decreasing-cardinality priorities. -/
set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 500 in
theorem boundary :
    (∀ S : Face, S ≠ univ → (pick S).card ≤ 2 ∧
      ∀ T : Face, (T ≠ univ ∧ pick T = pick S) ↔ (pick S ⊆ T ∧ T ⊆ univ \ v S)) ∧
    (∀ S : Face, S ≠ univ → S.card ≤ 2 ∧
      ∀ T : Face, (T ≠ univ ∧ T = S) ↔ (S ⊆ T ∧ T ⊆ S)) ∧
    (∀ S T : Face, S ≠ univ → T ⊆ S → S ≠ T → 3 - S.card < 3 - T.card) := by
  decide +kernel

end ThreePoints

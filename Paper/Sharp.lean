import Paper.Violators

/-! The three-alternative example of Brandt and Harrenstein, Example 1.
    We add the empty set and express the same blocks as a violator space. -/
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

theorem no_priority :
    ¬ ∃ p : Face → ℕ, ∀ S T : Face, T ⊆ S → pick S ≠ T → p (pick S) < p T := by
  rintro ⟨p, h⟩
  have h₀ := h {0, 1} {1} (by decide) (by decide)
  rw [show pick {0, 1} = {0} by decide] at h₀
  have h₁ := h {1, 2} {2} (by decide) (by decide)
  rw [show pick {1, 2} = {1} by decide] at h₁
  have h₂ := h {0, 2} {0} (by decide) (by decide)
  rw [show pick {0, 2} = {2} by decide] at h₂
  exact (lt_trans h₀ h₁).not_ge h₂.le

end ThreePoints

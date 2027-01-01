module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Intervals

@[expose] public section

/-! Ordering general cube partitions, and an induced-restriction proof of
    the deletion lemma which avoids a second induction over attachments. -/
namespace IntervalPriorityApplication
open Finset PairBasis
open scoped Classical

variable {X : Type} [DecidableEq X]
variable {A : Finset (Finset X)} {k : Finset X → Finset X}

/-- A free face of size at most two can be cut. Every induced restriction
    either has a surviving free vertex or is a cut of a single simplex. -/
theorem cut_by_restriction {e M : Finset X} (h : Glued A)
    (c : Cone A e M) (size : e.card ≤ 2) : Glued (avoid A e) := by
  refine SectionPeels.glue ?_ ((show Hereditary A from fun _ hs _ st =>
    h.down hs st).without e)
  intro W
  have r : M ∩ W ∈ A ∩ W.powerset :=
    mem_inter.mpr ⟨h.down c.mem inter_subset_left, mem_powerset.mpr inter_subset_right⟩
  rcases (h.slice W).outside r with small | ⟨x, off, T, v⟩
  · have eq : avoid A e ∩ W.powerset = avoid M.powerset e ∩ W.powerset := by
      ext S
      simp only [mem_inter, mem_avoid, mem_powerset]
      constructor
      · rintro ⟨⟨sa, ns⟩, sw⟩
        exact ⟨⟨(small S (mem_inter.mpr ⟨sa, mem_powerset.mpr sw⟩)).trans
          inter_subset_left, ns⟩, sw⟩
      · rintro ⟨⟨sm, ns⟩, sw⟩
        exact ⟨⟨h.down c.mem sm, ns⟩, sw⟩
    rw [eq]
    exact (joined_small M size).peels W
  · intro _
    obtain ⟨ta, tw⟩ := mem_inter.mp v.mem
    have keep : ¬e ⊆ T := fun et =>
      off ((v.sub.trans (subset_inter (c.greatest T ta et) (mem_powerset.mp tw)))
        (mem_singleton_self x))
    refine ⟨x, T, mem_inter.mpr ⟨mem_avoid.mpr ⟨ta, keep⟩, tw⟩, v.sub, ?_⟩
    intro S hs
    obtain ⟨sa, sw⟩ := mem_inter.mp hs
    exact v.greatest S (mem_inter.mpr ⟨(mem_avoid.mp sa).1, sw⟩)

/-- Unrestricted intervals, with no size or closure assumption on the domain. -/
def Cubes (A : Finset (Finset X)) (k : Finset X → Finset X) : Prop :=
  ∀ S ∈ A, ∃ D, ∀ T : Finset X, T ∈ A ∧ k T = k S ↔ k S ⊆ T ∧ T ⊆ D

theorem cube_laws : Cubes A k ↔
    (∀ S ∈ A, k S ⊆ S) ∧
    (∀ S ∈ A, ∀ T, k S ⊆ T → T ⊆ S → T ∈ A ∧ k T = k S) ∧
    (∀ S ∈ A, ∀ T ∈ A, k S = k T → S ∪ T ∈ A ∧ k (S ∪ T) = k S) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro S hs
      obtain ⟨D, b⟩ := h S hs
      exact ((b S).mp ⟨hs, rfl⟩).1
    · intro S hs T lo hi
      obtain ⟨D, b⟩ := h S hs
      exact (b T).mpr ⟨lo, hi.trans ((b S).mp ⟨hs, rfl⟩).2⟩
    · intro S hs T ht eq
      obtain ⟨D, b⟩ := h S hs
      obtain ⟨lo, hi⟩ := (b S).mp ⟨hs, rfl⟩
      exact (b _).mpr ⟨lo.trans subset_union_left,
        union_subset hi ((b T).mp ⟨ht, eq.symm⟩).2⟩
  · rintro ⟨sub, keep, join⟩ S hs
    let F := A.filter (fun T => k T = k S)
    obtain ⟨D, hd, top⟩ := exists_max_image F card ⟨S, mem_filter.mpr ⟨hs, rfl⟩⟩
    obtain ⟨da, eq⟩ := mem_filter.mp hd
    refine ⟨D, fun T => ⟨?_, ?_⟩⟩
    · rintro ⟨ta, same⟩
      obtain ⟨u, e⟩ := join D da T ta (eq.trans same.symm)
      have le := top _ (mem_filter.mpr ⟨u, e.trans eq⟩)
      exact ⟨same ▸ sub T ta, subset_union_right.trans
        (eq_of_subset_of_card_le subset_union_left le).ge⟩
    · rintro ⟨lo, hi⟩
      obtain ⟨ta, same⟩ := keep D da T (eq.symm ▸ lo) hi
      exact ⟨ta, same.trans eq⟩

theorem first_block (h : Cubes A k) (ha : A.Nonempty)
    {p : Finset X → ℕ} (rank : Ranks A k p) :
    ∃ b ∈ A, ∀ S ∈ A, b ⊆ S → k S = b := by
  obtain ⟨b, hb, minb⟩ := exists_min_image A p ha
  obtain ⟨sub, keep, _⟩ := cube_laws.mp h
  refine ⟨b, hb, ?_⟩
  intro S hs bs
  have hm := (keep S hs _ (Subset.refl _) (sub S hs)).1
  by_contra ne
  exact (minb _ hm).not_gt (rank S hs b bs ne)

/-- Matoušek's comparison on blocks, named by their bottoms.
    The first bottom lies in a member of the second block. -/
def CubeStep (A : Finset (Finset X)) (k : Finset X → Finset X)
    (b c : Finset X) : Prop :=
  b ∈ A.image k ∧ ∃ S ∈ A, k S = c ∧ b ⊆ S

/-- Reverse the order of reachable blocks. Nonbottom subsets come last. -/
theorem ranks_iff_acyclic :
    (∃ p, Ranks A k p) ↔ ∀ b c, Relation.ReflTransGen (CubeStep A k) b c →
      Relation.ReflTransGen (CubeStep A k) c b → b = c := by
  constructor
  · rintro ⟨p, rank⟩
    have path : ∀ b c, Relation.ReflTransGen (CubeStep A k) b c →
        p c ≤ p b ∧ (p c = p b → b = c) := by
      intro b c walk
      induction walk with
      | refl => exact ⟨le_rfl, fun _ => rfl⟩
      | @tail u v _ edge ih =>
        obtain ⟨_, S, hs, rfl, us⟩ := edge
        by_cases e : k S = u
        · rw [e]
          exact ih
        · have lt := lt_of_lt_of_le (rank S hs _ us e) ih.1
          exact ⟨lt.le, fun eq => (lt.ne eq).elim⟩
    intro b c f g
    exact (path b c f).2 (le_antisymm (path b c f).1 (path c b g).1)
  · intro anti
    let B := A.image k
    let reach (b : Finset X) := B.filter (Relation.ReflTransGen (CubeStep A k) b)
    refine ⟨fun b => if b ∈ B then (reach b).card else B.card + 1, ?_⟩
    intro S hs T sub ne
    have m : k S ∈ B := mem_image_of_mem k hs
    simp only [ite_eq_left m]
    by_cases ht : T ∈ B
    · rw [ite_eq_left ht]
      have edge : Relation.ReflTransGen (CubeStep A k) T (k S) :=
        .single ⟨ht, S, hs, rfl, sub⟩
      apply card_lt_card
      constructor
      · intro z hz
        obtain ⟨mz, ez⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨mz, edge.trans ez⟩
      · intro sup
        have z : T ∈ reach T := mem_filter.mpr ⟨ht, .refl⟩
        exact ne (anti _ _ (mem_filter.mp (sup z)).2 edge)
    · rw [ite_eq_right ht]
      exact Nat.lt_succ_of_le (card_le_card (filter_subset _ _))

end IntervalPriorityApplication

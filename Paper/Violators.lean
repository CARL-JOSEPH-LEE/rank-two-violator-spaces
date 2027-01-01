module
-- Module-system port for Palomar. Original source credits are in NOTICE.

/- The upstream bundle imports Mathlib. -/
public import Conjectures.SampleCompression.RankTwoIntervalPriority

@[expose] public section

namespace IntervalPriorityApplication

open Finset
open scoped Classical

variable {X : Type} {U : Finset X}

/-- Rank the given interval rule on an upper family of a simplex. -/
theorem row (B : Finset (Finset X)) (k : Finset X → Finset X)
    (inc : ∀ S ∈ B, S ⊆ U)
    (up : ∀ S ∈ B, ∀ T ⊆ U, S ⊆ T → T ∈ B)
    (law : ∀ S ∈ B, k S ∈ B ∧ k S ⊆ S ∧ (k S).card ≤ 2 ∧
      (∀ T, k S ⊆ T → T ⊆ S → k T = k S) ∧
      (∀ T ∈ B, k S = k T → S ∪ T ∈ B ∧ k (S ∪ T) = k S)) :
    ∃ p : Finset X → ℕ, ∀ S ∈ B, ∀ T ⊆ S, k S ≠ T → p (k S) < p T := by
  have answer := (Conjectures.SampleCompression.RankTwoIntervalPriority X U.powerset
    (fun S hs T st => mem_powerset.mpr (st.trans (mem_powerset.mp hs)))).2
  have peel : ∀ W : Finset X, (∃ S ∈ U.powerset ∩ W.powerset, S.Nonempty) →
      ∃ x : X, ∃ R ∈ U.powerset ∩ W.powerset, x ∈ R ∧
        ∀ S ∈ U.powerset ∩ W.powerset, x ∈ S → S ⊆ R := by
    rintro W ⟨S, hs, x, hx⟩
    have sub : ∀ T ∈ U.powerset ∩ W.powerset, T ⊆ U ∩ W :=
      fun T ht => subset_inter (mem_powerset.mp (mem_inter.mp ht).1)
        (mem_powerset.mp (mem_inter.mp ht).2)
    exact ⟨x, U ∩ W, mem_inter.mpr ⟨mem_powerset.mpr inter_subset_left,
      mem_powerset.mpr inter_subset_right⟩, sub S hs hx, fun T ht _ => sub T ht⟩
  exact (answer.mp peel).2 B (fun S hs => mem_powerset.mpr (inc S hs))
    (fun S hs T ht => up S hs T (mem_powerset.mp ht)) k law

/-- An inclusion-minimal subset with the same set of violators. -/
def Basis (V : Finset X → Finset X) (S e : Finset X) : Prop :=
  e ⊆ S ∧ V e = V S ∧ ∀ t ⊆ e, V t = V e → t = e

/-- A potential for the comparisons of Rüst and Škovroň. Equality along a
comparison is possible only for the same violators. No regularity is used. -/
theorem potential (U : Finset X) (V : Finset X → Finset X)
    (consistent : ∀ S ⊆ U, Disjoint S (V S))
    (locality : ∀ S T, S ⊆ T → T ⊆ U → Disjoint T (V S) → V S = V T)
    (unique : ∀ S ⊆ U, ∃! e, Basis V S e)
    (dim : ∀ S ⊆ U, ∀ e, Basis V S e → e.card ≤ 2) :
    ∃ w : Finset X → ℤ, ∀ S ⊆ U, ∀ T ⊆ U, Disjoint S (V T) →
      w S ≤ w T ∧ (w S = w T ↔ V S = V T) := by
  have pick : ∀ S, ∃ e, S ⊆ U → Basis V S e := by
    intro S
    by_cases hs : S ⊆ U
    · obtain ⟨e, h, _⟩ := unique S hs
      exact ⟨e, fun _ => h⟩
    · exact ⟨∅, fun sub => (hs sub).elim⟩
  choose k hk using pick
  have pass : ∀ S ⊆ U, ∀ T ⊆ U, k S ⊆ T → V S = V T → k T = k S := by
    intro S hs T ht sub eq
    have b := hk S hs
    exact (unique T ht).unique (hk T ht) ⟨sub, b.2.1.trans eq, b.2.2⟩
  have bigger : ∀ S ⊆ U, ∀ T ⊆ U, Disjoint S (V T) → k (S ∪ T) = k T := by
    intro S hs T ht same
    exact pass T ht _ (union_subset hs ht) ((hk T ht).1.trans subset_union_right)
      (locality T _ subset_union_right (union_subset hs ht)
        (disjoint_union_left.mpr ⟨same, consistent T ht⟩))
  have law : ∀ S ∈ U.powerset, k S ∈ U.powerset ∧ k S ⊆ S ∧ (k S).card ≤ 2 ∧
      (∀ T, k S ⊆ T → T ⊆ S → k T = k S) ∧
      (∀ T ∈ U.powerset, k S = k T → S ∪ T ∈ U.powerset ∧ k (S ∪ T) = k S) := by
    intro S h
    have hs := mem_powerset.mp h
    have b := hk S hs
    refine ⟨mem_powerset.mpr (b.1.trans hs), b.1, dim S hs _ b, ?_, ?_⟩
    · intro T sub ts
      have comp : Disjoint T (V (k S)) := by
        rw [b.2.1]
        exact (consistent S hs).mono_left ts
      exact pass S hs T (ts.trans hs) sub
        (b.2.1.symm.trans (locality _ _ sub (ts.trans hs) comp))
    · intro T ht eq
      have ht' := mem_powerset.mp ht
      have same := b.2.1.symm.trans ((congrArg V eq).trans (hk T ht').2.1)
      have d : Disjoint S (V T) := same ▸ consistent S hs
      exact ⟨mem_powerset.mpr (union_subset hs ht'), (bigger S hs T ht' d).trans eq.symm⟩
  obtain ⟨p, first⟩ := row U.powerset k (fun _ hs => mem_powerset.mp hs)
    (fun _ _ _ ht _ => mem_powerset.mpr ht) law
  refine ⟨fun S => -(p (k S) : ℤ), ?_⟩
  intro S hs T ht comp
  have win := bigger S hs T ht comp
  have equal : V S = V T ↔ k S = k T := by
    constructor
    · intro eq
      have t : k (S ∪ T) = k S :=
        pass _ hs _ (union_subset hs ht) ((hk S hs).1.trans subset_union_left)
          (eq.trans (locality _ _ subset_union_right (union_subset hs ht)
            (disjoint_union_left.mpr ⟨comp, consistent T ht⟩)))
      exact t.symm.trans win
    · intro eq
      exact (hk _ hs).2.1.symm.trans ((congrArg V eq).trans (hk _ ht).2.1)
  rw [equal]
  by_cases eq : k S = k T
  · simp [eq]
  · have lt := first _ (mem_powerset.mpr (union_subset hs ht)) (k S)
      ((hk S hs).1.trans subset_union_left) (fun e => eq (e.symm.trans win))
    rw [win] at lt
    change -(p (k S) : ℤ) ≤ -(p (k T) : ℤ) ∧
      (-(p (k S) : ℤ) = -(p (k T) : ℤ) ↔ k S = k T)
    have strict : -(p (k S) : ℤ) < -(p (k T) : ℤ) :=
      neg_lt_neg (Int.ofNat_lt.mpr lt)
    exact ⟨strict.le, iff_of_false strict.ne eq⟩

/-- The local comparison on constraint subsets, with its ground set explicit. -/
def Compare (U : Finset X) (V : Finset X → Finset X) (S T : Finset X) : Prop :=
  S ⊆ U ∧ T ⊆ U ∧ Disjoint S (V T)

/-- Every closed comparison chain has constant violator set. In particular,
the transitive closure on distinct bases is antisymmetric. -/
theorem acyclic (U : Finset X) (V : Finset X → Finset X)
    (consistent : ∀ S ⊆ U, Disjoint S (V S))
    (locality : ∀ S T, S ⊆ T → T ⊆ U → Disjoint T (V S) → V S = V T)
    (unique : ∀ S ⊆ U, ∃! e, Basis V S e)
    (dim : ∀ S ⊆ U, ∀ e, Basis V S e → e.card ≤ 2) :
    ∀ S T, Relation.TransGen (Compare U V) S T → Relation.TransGen (Compare U V) T S →
      V S = V T ∧ (Basis V S S → Basis V T T → S = T) := by
  obtain ⟨w, bound⟩ := potential U V consistent locality unique dim
  have chain : ∀ {S T}, Relation.TransGen (Compare U V) S T →
      S ⊆ U ∧ T ⊆ U ∧ w S ≤ w T ∧ (w S = w T → V S = V T) := by
    intro S T r
    induction r with
    | single h =>
      obtain ⟨a, b, c⟩ := h
      obtain ⟨le, eq⟩ := bound _ a _ b c
      exact ⟨a, b, le, eq.mp⟩
    | tail _ h ih =>
      obtain ⟨a, b, c⟩ := h
      obtain ⟨le, eq⟩ := bound _ a _ b c
      obtain ⟨i, _, l, e⟩ := ih
      exact ⟨i, b, l.trans le, fun t =>
        (e (le_antisymm l (le.trans t.ge))).trans (eq.mp (le_antisymm le (t.ge.trans l)))⟩
  intro S T f g
  obtain ⟨hs, ht, le, same⟩ := chain f
  have eq := same (le_antisymm le (chain g).2.2.1)
  refine ⟨eq, ?_⟩
  intro a b
  have avoid : Disjoint T (V S) := by rw [eq]; exact consistent T ht
  have ext := locality S _ subset_union_left (union_subset hs ht)
    (disjoint_union_left.mpr ⟨consistent S hs, avoid⟩)
  exact (unique _ (union_subset hs ht)).unique
    ⟨subset_union_left, ext, a.2.2⟩ ⟨subset_union_right, eq.symm.trans ext, b.2.2⟩

end IntervalPriorityApplication

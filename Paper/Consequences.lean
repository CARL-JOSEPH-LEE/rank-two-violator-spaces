module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Violators

@[expose] public section

/-! The two conventions for nondegeneracy and an integer value on the
    original constraints. All quantifiers are restricted to a finite ground set. -/
namespace IntervalPriorityApplication

open Finset
open scoped Classical

variable {X : Type} {U : Finset X} {V : Finset X → Finset X}

theorem basis_exists (V : Finset X → Finset X) (S : Finset X) :
    ∃ e, Basis V S e := by
  let A := S.powerset.filter fun e => V e = V S
  have hx : S ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl S), rfl⟩
  obtain ⟨e, he, hm⟩ := exists_min_image A card ⟨S, hx⟩
  obtain ⟨sub, eq⟩ := mem_filter.mp he
  have es := mem_powerset.mp sub
  refine ⟨e, es, eq, ?_⟩
  intro t te vt
  exact eq_of_subset_of_card_le te (hm t (mem_filter.mpr
    ⟨mem_powerset.mpr (te.trans es), vt.trans eq⟩))

/-- Rüst uses injectivity on bases. Škovroň uses uniqueness for each set. -/
theorem nondegenerate_iff
    (cons : ∀ S ⊆ U, Disjoint S (V S))
    (loc : ∀ S T, S ⊆ T → T ⊆ U → Disjoint T (V S) → V S = V T) :
    (∀ S ⊆ U, ∃! e, Basis V S e) ↔
      ∀ e ⊆ U, ∀ f ⊆ U, Basis V e e → Basis V f f → V e = V f → e = f := by
  constructor
  · intro un e he f hf be bf eq
    have sub := union_subset he hf
    have val := loc e _ subset_union_left sub
      (disjoint_union_left.mpr ⟨cons e he, eq.symm ▸ cons f hf⟩)
    exact (un _ sub).unique
      ⟨subset_union_left, val, be.2.2⟩
      ⟨subset_union_right, eq.symm.trans val, bf.2.2⟩
  · intro inj S hs
    obtain ⟨e, be⟩ := basis_exists V S
    refine ⟨e, be, fun f bf => ?_⟩
    exact inj f (bf.1.trans hs) e (be.1.trans hs)
      ⟨Subset.refl _, rfl, bf.2.2⟩ ⟨Subset.refl _, rfl, be.2.2⟩
      (bf.2.1.trans be.2.1.symm)

/-- The interval with lower endpoint e has upper endpoint U minus V(e). -/
theorem fibre
    (cons : ∀ S ⊆ U, Disjoint S (V S))
    (loc : ∀ S T, S ⊆ T → T ⊆ U → Disjoint T (V S) → V S = V T)
    (un : ∀ S ⊆ U, ∃! e, Basis V S e)
    {e : Finset X} (he : e ⊆ U) (be : Basis V e e) (S : Finset X) (hs : S ⊆ U) :
    V S = V e ↔ e ⊆ S ∧ S ⊆ U \ V e := by
  constructor
  · intro eq
    obtain ⟨f, bf⟩ := (un S hs).exists
    have fe := (nondegenerate_iff cons loc).mp un f (bf.1.trans hs) e he
      ⟨Subset.refl _, rfl, bf.2.2⟩ be (bf.2.1.trans eq)
    refine ⟨fe ▸ bf.1, ?_⟩
    intro x hx
    exact mem_sdiff.mpr ⟨hs hx, fun h => disjoint_left.mp (cons S hs) hx (eq.symm ▸ h)⟩
  · rintro ⟨se, sub⟩
    exact (loc e S se hs (disjoint_left.mpr fun _ h => (mem_sdiff.mp (sub h)).2)).symm

/-- Inclusion is monotone. Equal values on nested sets preserve exactly the
    violators, and a single constraint raises the value exactly when it violates. -/
theorem lp_value (U : Finset X) (V : Finset X → Finset X)
    (cons : ∀ S ⊆ U, Disjoint S (V S))
    (loc : ∀ S T, S ⊆ T → T ⊆ U → Disjoint T (V S) → V S = V T)
    (un : ∀ S ⊆ U, ∃! e, Basis V S e)
    (dim : ∀ S ⊆ U, ∀ e, Basis V S e → e.card ≤ 2) :
    ∃ w : Finset X → ℤ,
      (∀ S T, S ⊆ T → T ⊆ U →
        w S ≤ w T ∧ (w S = w T ↔ V S = V T)) ∧
      (∀ S ⊆ U, ∀ x ∈ U, x ∈ V S ↔ w S < w (insert x S)) := by
  obtain ⟨w, hw⟩ := potential U V cons loc un dim
  have mono : ∀ S T, S ⊆ T → T ⊆ U → w S ≤ w T ∧ (w S = w T ↔ V S = V T) :=
    fun S T st tu => hw S (st.trans tu) T tu ((cons T tu).mono_left st)
  refine ⟨w, mono, ?_⟩
  intro S hs x hx
  have hu : insert x S ⊆ U := insert_subset hx hs
  obtain ⟨le, eq⟩ := mono S _ (subset_insert x S) hu
  constructor
  · intro vx
    apply lt_of_le_of_ne le
    intro same
    exact disjoint_left.mp (cons _ hu) (mem_insert_self x S) ((eq.mp same) ▸ vx)
  · intro lt
    by_contra no
    have keep := loc S _ (subset_insert x S) hu
      (disjoint_insert_left.mpr ⟨no, cons S hs⟩)
    exact lt.ne (eq.mpr keep)

/-- A sublist I succeeds on J and is inclusion-minimal for this property. -/
def MinimalSuccess (wins : Finset X → Finset X → Prop) (J I : Finset X) : Prop :=
  I ⊆ J ∧ wins I J ∧ ∀ K ⊆ I, wins K J → K = I

/-- Ordered-rule criterion on one finite list. A projective rule supplies
    consistency, locality and the displayed success test. -/
theorem ordered (U : Finset X) (V : Finset X → Finset X)
    (wins : Finset X → Finset X → Prop)
    (cons : ∀ S ⊆ U, Disjoint S (V S))
    (loc : ∀ S T, S ⊆ T → T ⊆ U → Disjoint T (V S) → V S = V T)
    (test : ∀ I J, I ⊆ J → J ⊆ U → (wins I J ↔ Disjoint J (V I)))
    (unique : ∀ J ⊆ U, ∃! I, MinimalSuccess wins J I)
    (size : ∀ J ⊆ U, ∀ I, MinimalSuccess wins J I → I.card ≤ 2) :
    ∃ w : Finset X → ℤ, ∀ I J, I ⊆ J → J ⊆ U →
      w I ≤ w J ∧ (w I = w J ↔ wins I J) := by
  have ok : ∀ I J, I ⊆ J → J ⊆ U → (wins I J ↔ V I = V J) := by
    intro I J ij ju
    rw [test I J ij ju]
    exact ⟨loc I J ij ju, fun e => e.symm ▸ cons J ju⟩
  have iffB : ∀ J ⊆ U, ∀ I, Basis V J I ↔ MinimalSuccess wins J I := by
    intro J ju I
    constructor
    · rintro ⟨ij, eq, minimal⟩
      exact ⟨ij, (ok _ _ ij ju).mpr eq, fun K ki h =>
        minimal K ki (((ok _ _ (ki.trans ij) ju).mp h).trans eq.symm)⟩
    · rintro ⟨ij, win, minimal⟩
      have eq := (ok _ _ ij ju).mp win
      exact ⟨ij, eq, fun K ki e =>
        minimal K ki ((ok _ _ (ki.trans ij) ju).mpr (e.trans eq))⟩
  have one : ∀ J ⊆ U, ∃! I, Basis V J I := by
    intro J ju
    obtain ⟨I, hI, hi⟩ := unique J ju
    exact ⟨I, (iffB J ju I).mpr hI,
      fun K hk => hi K ((iffB J ju K).mp hk)⟩
  obtain ⟨w, rank, _⟩ := lp_value U V cons loc one
    (fun J ju I h => size J ju I ((iffB J ju I).mp h))
  refine ⟨w, fun I J ij ju => ?_⟩
  exact ⟨(rank _ _ ij ju).1, (rank _ _ ij ju).2.trans (ok _ _ ij ju).symm⟩

end IntervalPriorityApplication

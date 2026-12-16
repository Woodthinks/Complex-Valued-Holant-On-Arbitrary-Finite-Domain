import Holant.CookRealized

/-! Global correction factors for fixed block substitutions. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle
open scoped Classical

variable {C D L : Type} [Fintype C] [DecidableEq C] [Fintype D] {A : Bundle C}
variable {ε : Bool} {ok : Answer → Prop} {R : Presentation ℂ}
variable {S : Set (Gate A D)}

theorem Net.scale (G : Net A L) (T : L → Gate A D) (a : L → ℂ) :
    G.value (fun i => a i • T i) = (∏ i, a (G.label i)) * G.value T := by
  simp only [Net.value, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.mul_sum]

theorem Solver.scale [Fintype L] {T : L → Gate A D} (h : Solver ε ok R T)
    (a : L → ℂ) (ha : ∀ i, Fractional R.map (a i)) :
    Solver ε ok R (fun i => a i • T i) := by
  intro X enc G p
  have w : Exact ε ok (atIndex enc (fun x => (G x).n)) R.basis R.map
      (fun y => a ((G y.1).label y.2)) := by
    let k := fun y : Range (fun x => (G x).n) => (G y.1).label y.2
    apply (Exact.sum_fixed (u := fun y i => if k y = i then a i else 0)
      (fun i => (p.tag.eq (.const _ i)).exactValue (.constant _ _ (ha i)) (.zero _ _ _))).cong
    intro y
    simp [k]
  apply ((Exact.product (fun x i => a ((G x).label i)) p.order w).mul (h G p)).cong
  intro x
  exact ((G x).scale T a).symm

def scaled (S : Set (Gate A D)) : Set (Gate A D) :=
  {M | ∃ a : ℂ, IsAlgebraic ℚ a ∧ ∃ N ∈ S, a • N = M}

omit [Fintype C] [DecidableEq C] [Fintype D] in
theorem scaled_mem {M : Gate A D} (h : M ∈ S) : M ∈ scaled S :=
  ⟨1,isAlgebraic_one,M,h,one_smul _ _⟩

omit [Fintype C] [DecidableEq C] [Fintype D] in
theorem scaled_of_multiple {M : Gate A D} {a : ℂ}
    (ha : IsAlgebraic ℚ a) (hz : a ≠ 0) (h : a • M ∈ S) : M ∈ scaled S :=
  ⟨a⁻¹,ha.inv,_,h,inv_smul_smul₀ hz _⟩

theorem FiniteSupply.scale (s : FiniteSupply ε ok S) : FiniteSupply ε ok (scaled S) := by
  intro U fin sub
  let : Fintype U := fin.fintype
  choose a ha T hT e using fun M : U => sub M.property
  have r : Set.range T ⊆ S := by rintro _ ⟨i,rfl⟩; exact hT i
  obtain ⟨K,fk,ak,p⟩ := s _ (Set.finite_range T) r
  refine ⟨K ∪ Set.range a,fk.union (Set.finite_range a),?_,?_⟩
  · rintro _ (h|⟨i,rfl⟩)
    · exact ak _ h
    · exact ha i
  intro R h
  have old : Solver ε ok R T := p R (fun z hz => h z (Or.inl hz)) T (fun i => ⟨i,rfl⟩)
  have v : Solver ε ok R (fun i => a i • T i) := old.scale a (fun i => h _ (Or.inr ⟨i,rfl⟩))
  apply v.pool.restrict
  intro M hm
  exact ⟨⟨M,hm⟩,e _⟩

end Holant.Cook.Directed

import Holant.CookPoolGrid

/-! Joint polynomial-time evaluation is preserved under finite products.
At an invertible algebraic point of the scalar-saturated cone, a fixed
finite list of those products suffices by the word-grid theorem. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle Interpolation
open scoped Classical

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] {A : Bundle C}
variable {ε : Bool} {ok : Answer → Prop} {S T : Set (Gate A D)} {U : Gate A D}

namespace FiniteSupply

omit [DecidableEq D] in
theorem restrict (s : FiniteSupply ε ok S) (e : T ⊆ S) : FiniteSupply ε ok T :=
  fun V hV g => s V hV (g.trans e)

theorem monoid (s : FiniteSupply ε ok S) (one : 1 ∈ S) :
    FiniteSupply ε ok (Submonoid.closure S : Set (Gate A D)) := by
  intro V fin sub
  induction V, fin using Set.Finite.induction_on with
  | empty => exact (s ∅ Set.finite_empty (Set.empty_subset S))
  | @insert m V _ fin _ =>
    let J := insert m V
    have src (v : J) : v.val ∈ Submonoid.closure S := sub v.property
    choose l rel eq using fun v => Submonoid.exists_list_of_mem_closure (src v)
    let : Fintype J := (fin.insert m).fintype
    let B := ⋃ v : J, {y | y ∈ l v}
    have f : B.Finite := Set.finite_iUnion (fun v => (l v).finite_toSet)
    have r : B ⊆ S := by
      intro y hy
      obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hy
      exact rel v y hv
    have p := s (insert 1 B) (f.insert _) (Set.insert_subset one r)
    apply (p.monoid (Set.mem_insert _ _)).restrict
    intro y hy
    let v : J := ⟨y,hy⟩
    change v.val ∈ Submonoid.closure (insert 1 B)
    rw [← eq v]
    apply Submonoid.list_prod_mem
    intro a h
    exact Submonoid.subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨v,h⟩))

theorem insert_grid (s : FiniteSupply ε ok S) (one : 1 ∈ S)
    (l : List (Gate A D)) (hl : ∀ M ∈ l, M ∈ S ∧ Algebraic M)
    {V : Gate A D} (hv : V ∈ S ∧ Algebraic V) (hu : Algebraic U)
    (span : ∀ q, ∃ c : (Fin l.length → Fin (Interpolation.width (State A D) (State A D) q+1)) → ℂ,
      ∑ e, c e • power q (tab (grid (Interpolation.width (State A D) (State A D) q) l e * V)) =
        power q (tab U)) :
    FiniteSupply ε ok (insert U S) := by
  intro B fin sub
  let J := (B ∩ S) ∪ {M | M ∈ l}
  have f : J.Finite := (fin.inter_of_left _).union l.finite_toSet
  have r : J ⊆ S := by
    rintro M (h|h)
    · exact h.2
    · exact (hl M h).1
  have a := s (insert 1 (insert V J)) ((f.insert _).insert _)
    (Set.insert_subset one (Set.insert_subset hv.1 r))
  have old : B ∩ S ⊆ insert 1 (insert V J) :=
    fun _ h => Or.inr (Or.inr (Or.inl h))
  apply (a.insert_grid (Set.mem_insert _ _) l
    (fun M h => ⟨Or.inr (Or.inr (Or.inr h)),(hl M h).2⟩)
    ⟨Or.inr (Or.inl rfl),hv.2⟩ hu span).restrict
  intro M h
  rcases sub h with e|hs
  · exact Or.inl e
  · exact Or.inr (old ⟨h,hs⟩)

variable (K : Type) [Field K] [CharZero K] [Algebra K ℂ] [FiniteDimensional ℚ K]

theorem algebraic_of_over (h : Over K S) (M : Gate A D)
    (m : M ∈ Submonoid.closure S) : Algebraic M := by
  have lift : ∃ V : Matrix (State A D) (State A D) K, V.map (algebraMap K ℂ) = M := by
    induction m using Submonoid.closure_induction with
    | mem a ha => exact h a ha
    | one => exact ⟨1,by rw [← RingHom.mapMatrix_apply,map_one]⟩
    | mul a b _ _ ih jh =>
      obtain ⟨x,rfl⟩ := ih
      obtain ⟨y,rfl⟩ := jh
      exact ⟨x*y,Matrix.map_mul⟩
  obtain ⟨V,rfl⟩ := lift
  intro i j
  exact IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ K ℂ)
    (Algebra.IsAlgebraic.isAlgebraic (V i j))

theorem insert_unit (s : FiniteSupply ε ok S) (one : 1 ∈ S) (h : Over K S)
    (alg : Algebraic U) (u : IsUnit U) (mem : tab U ∈ cone (tab '' S)) :
    FiniteSupply ε ok (insert U S) := by
  obtain ⟨l,hl,he⟩ := invertible_blocks K h
  have m (M) (hm : M ∈ l) : M ∈ Submonoid.closure S :=
    Submonoid.closure_mono (fun _ e => e.1) (hl M hm)
  have src := s.monoid one
  have p : (1 : Gate A D) ∈ Submonoid.closure S := Submonoid.one_mem _
  apply (src.insert_grid p l
    (fun M hm => ⟨m M hm,algebraic_of_over K h M (m M hm)⟩)
    (V := 1) ⟨p,algebraic_of_over K h _ p⟩ alg ?_).restrict
  · exact Set.insert_subset_insert (fun _ hx => Submonoid.subset_closure hx)
  apply grid_expansion
  apply cone_mono _ (he _ u mem)
  rintro _ ⟨a,ha,rfl⟩
  exact subset_cone _ ⟨⟨a,ha⟩,congrArg tab (Matrix.mul_one _)⟩

end FiniteSupply
end Holant.Cook.Directed

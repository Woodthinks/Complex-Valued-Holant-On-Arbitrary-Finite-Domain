import Holant.CookDouble
import Holant.CookPoolUnit
import Holant.SpecializationGraph
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The directed graph endpoint, starting at a cone membership and
ending with a stack-machine reduction for each counting verifier. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle Interpolation Channel Channel.Mixing

variable {C D X Y : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable (A : Bundle C) (f : State A D ≃ X) {S : Set (Op (X × X))}

omit [DecidableEq D] in
theorem expand_cone {U : Op (X × X)} (mem : tab U ∈ cone (tab '' S)) :
    tab (expand A f U) ∈ cone (tab '' (expand A f '' S)) := by
  let p := doubleBasis A f
  let g := fun v : (X × X) × (X × X) → ℂ =>
    fun i : State A.double D × State A.double D => v (p i.1,p i.2)
  apply cone_substitution (f := g) (fun i => Regular.var (p i.1,p i.2))
    (fun _ _ a => ⟨a,rfl⟩) _ mem
  rintro _ ⟨M,hM,rfl⟩
  exact subset_cone _ ⟨_,⟨M,hM,rfl⟩,rfl⟩

theorem fractional_rat (R : Presentation ℂ) (q : ℚ) : Fractional R.map (q : ℂ) := by
  refine ⟨q.num,q.den,?_,?_⟩
  · rw [map_natCast]
    exact Nat.cast_ne_zero.mpr q.den_nz
  · rw [map_intCast,map_natCast,mul_comm]
    exact (div_eq_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp (Rat.cast_def _).symm

variable [Fintype X] [DecidableEq X] {encode answer : Y → Word}

theorem graph_hard (K : Type) [Field K] [CharZero K] [Algebra K ℂ] [FiniteDimensional ℚ K]
    (legal : ∃ a, Matches encode answer a) (one : 1 ∈ S) (hs : Over K S)
    (s : FiniteSupply true (Matches encode answer) (expand A f '' S)) (g : GraphIn S) :
    Hard encode answer := by
  have alg : Specialization.AlgebraicSet (tab '' S) := by
    rintro _ ⟨M,hM,rfl⟩ ⟨i,j⟩
    obtain ⟨t,rfl⟩ := hs M hM
    exact IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ K ℂ)
      (Algebra.IsAlgebraic.isAlgebraic (t i j))
  obtain ⟨I,_,P,b,h,m,q⟩ := Specialization.graph_endpoint alg g
  let U := graphArray P (weights b)
  have unit : IsUnit (expand A f U) :=
    h.invertible.map (Matrix.reindexAlgEquiv ℂ ℂ (doubleBasis A f).symm)
  have compat : Over K (expand A f '' S) := by
    rintro _ ⟨M,hm,rfl⟩
    obtain ⟨V,rfl⟩ := hs M hm
    exact ⟨V.submatrix (doubleBasis A f) (doubleBasis A f),rfl⟩
  have identity : (1 : Gate A.double D) ∈ expand A f '' S :=
    ⟨1,one,expand_one A f⟩
  have p := s.insert_unit K identity compat
    (U := expand A f U) (fun _ _ => q _ _) unit (expand_cone A f m)
  let t := fun i => expand A f (TwoWire.withId U i)
  have sub : Set.range t ⊆ insert (expand A f U) (expand A f '' S) := by
    rintro _ ⟨_|_,rfl⟩
    · exact Or.inr ⟨1,one,rfl⟩
    · exact Or.inl rfl
  obtain ⟨R,r⟩ := (p _ (Set.finite_range t) sub).obtain_pool
  refine hard_of_expansion A f legal h ?_ (r t (fun i => ⟨i,rfl⟩))
  intro i j
  obtain ⟨w,hw⟩ := weights_rational b i j
  rw [hw,Complex.ofReal_ratCast]
  exact fractional_rat R w

end Holant.Cook.Directed

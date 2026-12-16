import Holant.Cone
import Holant.SpecializationFixed

/-!
# Specializing cone membership

The orbit of available tensors can be infinite. Noetherianity replaces
its membership tests by finitely many homogeneous layers. In each layer
a span proof is finite, so every fixed algebraic generating tensor stays
unchanged under the simultaneous substitution.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Specialization
open Holant.Interpolation Filter

variable {I : Type} [Fintype I]

theorem finite_layers (S : Set (I → ℂ)) :
    ∃ t : Finset ℕ, ∀ v : I → ℂ, v ∈ cone S ↔ ∀ n ∈ t, power n v ∈ layer S n := by
  classical
  let Z := Σ n : ℕ, ↥(layer S n).dualAnnihilator
  have e (i : Z) := power_functional i.1 i.2.val
  choose p hp using e
  obtain ⟨u,hu⟩ := Directed.finite_zero_subfamily p
  refine ⟨u.image Sigma.fst,fun v => ⟨fun h n _ => power_mem_layer h n,?_⟩⟩
  intro h
  have hz : ∀ i : Z, MvPolynomial.eval v (p i) = 0 := by
    apply (hu (MvPolynomial.eval v)).mpr
    intro i hi
    rw [hp]
    exact (Submodule.mem_dualAnnihilator i.2.val).mp i.2.property _
      (h _ (Finset.mem_image_of_mem Sigma.fst hi))
  apply mem_cone_of_powers
  intro n
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := layer S n),
    Submodule.mem_dualCoannihilator]
  intro L hL
  have he := hz ⟨n,L,hL⟩
  rw [hp] at he
  exact he

def AlgebraicSet (S : Set (I → ℂ)) := ∀ u ∈ S, ∀ i, IsAlgebraic ℚ (u i)

theorem span_sub {S : Set (I → ℂ)} (h : AlgebraicSet S) {v : I → ℂ}
    (hv : v ∈ Submodule.span ℂ S) :
    ∀ᶠ k in along, (fun i => sub k (v i)) ∈ Submodule.span ℂ S := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    filter_upwards [eventually_all.mpr (fun i => fixed (h v hv i))] with k hk
    rw [show (fun i => sub k (v i)) = v from funext hk]
    exact Submodule.subset_span hv
  | zero =>
    filter_upwards [sub_zero] with k hk
    rw [show (fun i => sub k ((0 : I → ℂ) i)) = 0 from funext fun _ => hk]
    exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    filter_upwards [hu,hv,eventually_all.mpr (fun i => sub_add (u i) (v i))] with k a b e
    rw [show (fun i => sub k ((u + v) i)) =
      (fun i => sub k (u i)) + (fun i => sub k (v i)) from funext e]
    exact Submodule.add_mem _ a b
  | smul z v _ hv =>
    filter_upwards [hv,eventually_all.mpr (fun i => sub_mul z (v i))] with k a e
    rw [show (fun i => sub k ((z • v) i)) = sub k z • (fun i => sub k (v i)) from funext e]
    exact Submodule.smul_mem _ _ a

theorem layers_sub {S : Set (I → ℂ)} (h : AlgebraicSet S) {v : I → ℂ}
    (hv : v ∈ cone S) (n : ℕ) :
    ∀ᶠ k in along, power n (fun i => sub k (v i)) ∈ layer S n := by
  have g : AlgebraicSet (power n '' S) := by
    rintro _ ⟨w,hw,rfl⟩ y
    rw [← mem_algebraicClosure_iff,power]
    exact prod_mem (fun i _ => mem_algebraicClosure_iff.mpr (h _ hw (y i)))
  have e : ∀ᶠ k in along, ∀ y, sub k (power n v y) = power n (fun i => sub k (v i)) y :=
    eventually_all.mpr (fun y => sub_prod (fun i => v (y i)))
  filter_upwards [span_sub g (power_mem_layer hv n),e] with k a b
  rw [← funext b]
  exact a

theorem cone_sub {S : Set (I → ℂ)} (h : AlgebraicSet S) {v : I → ℂ}
    (hv : v ∈ cone S) : ∀ᶠ k in along, (fun i => sub k (v i)) ∈ cone S := by
  obtain ⟨t,ht⟩ := finite_layers S
  have e : ∀ᶠ k in along, ∀ n ∈ t, power n (fun i => sub k (v i)) ∈ layer S n := by
    rw [eventually_all_finset]
    exact fun n _ => layers_sub h hv n
  exact e.mono fun _ he => (ht _).mpr he

end Holant.Specialization

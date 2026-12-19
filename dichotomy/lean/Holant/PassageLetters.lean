import Holant.PassageTransfer
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Point evaluations on the centered edge mode spaces. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Pauli.Sites
open Matrix Channel Cook.Directed Conditional Change Assembly Gauge
open Holant.Pauli.Torus
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Nonempty D] (N : Sites S I (fun _ => D))

namespace Toral
open Holant.Cartan.Network
variable {N} (r : N.Toral) {J : Type} (pin : (Σ v,I v) ≃ J × Bool)

open Change.Torus Holant.Cartan Finset

open scoped RealInnerProductSpace

@[instance_reducible] def modeNorm (c : J) : NormedAddCommGroup (r.mode pin c) :=
  (r.form pin c).toNormedAddCommGroup

@[instance_reducible] def modeSemi (c : J) : SeminormedAddCommGroup (r.mode pin c) :=
  (r.modeNorm pin c).toSeminormedAddCommGroup

attribute [local instance high] modeNorm modeSemi

@[instance_reducible] def modeSpace (c : J) : InnerProductSpace ℝ (r.mode pin c) :=
  InnerProductSpace.ofCore (r.form pin c).toCore

attribute [local instance high] modeSpace

theorem finrank (c : J) : Module.finrank ℝ (r.mode pin c) ≤ Fintype.card D := by
  simpa only [Module.finrank_pi] using (r.mode pin c).finrank_le

def atName (c : J) (d : D) : r.mode pin c →ₗ[ℝ] ℝ :=
  (LinearMap.proj (r.name pin c d)).comp (r.mode pin c).subtype

private theorem represent {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] (u : Y →ₗ[ℝ] ℝ) : ∃ y, ∀ x, ⟪y,x⟫ = u x := by
  let := FiniteDimensional.complete ℝ Y
  exact ⟨(InnerProductSpace.toDual ℝ Y).symm u.toContinuousLinearMap,
    fun _ => InnerProductSpace.toDual_symm_apply⟩

def probe (c : J) (d : D) : r.mode pin c :=
  (represent (Y := r.mode pin c) (r.atName pin c d)).choose

theorem probe_dot (c : J) (d : D) (x : r.mode pin c) :
    ⟪r.probe pin c d,x⟫ = x.val (r.name pin c d) :=
  (represent (Y := r.mode pin c) (r.atName pin c d)).choose_spec x

theorem probe_total (c : J) (x y : r.mode pin c)
    (he : ∀ d, ⟪r.probe pin c d,x⟫ = ⟪r.probe pin c d,y⟫) : x = y := by
  let p := pin.symm (c,false)
  apply Subtype.ext
  apply Weight.onLabels_inj (U := toral (N.returnSet p) (r.Q p)) (a := r.a p)
    x.property.1 y.property.1
  intro i
  have e := he (N.code p i)
  rw [r.probe_dot,r.probe_dot,name,Function.leftInverse_invFun (N.code _).injective i] at e
  exact e

theorem centered_price (c : J) (z : N.Kept (pin.symm (c,false)) → ℝ)
    (hz : z ∈ toral (N.returnSet (pin.symm (c,false))) (r.Q (pin.symm (c,false)))) :
    ∃ x : r.mode pin c, ∃ k : ℝ, ∀ i, x.val (r.a (pin.symm (c,false)) i) = z i - k := by
  let p := pin.symm (c,false)
  let k := ∑ i, r.freq p i * z i
  let L := r.L.spot p.1
  have hs := const_toral (L.one_mem p.2) (L.mul p.2) (r.Q p) k
  obtain ⟨u,hu,he⟩ := (r.names.names p).factor ((toral _ _).sub_mem hz hs)
  refine ⟨⟨u,hu,?_⟩,k,fun i => (he i).symm⟩
  change ∑ d, r.masses pin c d * u d = 0
  rw [r.masses_first,← Weight.push]
  change ∑ i, r.freq p i * u (r.a p i) = 0
  simp only [← he,Pi.sub_apply,mul_sub,sum_sub_distrib,← sum_mul]
  rw [r.freq_sum,one_mul]
  exact sub_self _

theorem probe_eq (c : J) (d e : D) :
    r.probe pin c d = r.probe pin c e ↔ r.name pin c d = r.name pin c e := by
  constructor
  · intro he
    let p := pin.symm (c,false)
    apply (r.names.names p _ _).mpr
    intro z hz
    obtain ⟨x,k,ht⟩ := r.centered_price pin c z hz
    have hh := congrArg (fun u : r.mode pin c => ⟪u,x⟫) he
    simp only [r.probe_dot,name,ht] at hh
    exact sub_left_inj.mp hh
  intro he
  apply (r.form pin c).ext
  intro x
  change ⟪r.probe pin c d,x⟫ = ⟪r.probe pin c e,x⟫
  rw [r.probe_dot,r.probe_dot,he]

variable {pin} (h : Aligned N.sides pin) {v : V} {i j : I v}

theorem transfer_reverse (hij : i ≠ j) :
    LinearMap.adjoint (𝕜 := ℝ) (E := r.mode pin (pin ⟨v,j⟩).1) (F := r.mode pin (pin ⟨v,i⟩).1)
        (r.transfer h hij) = r.transfer h hij.symm :=
  ((LinearMap.eq_adjoint_iff _ _).mpr (r.paired_transfer h hij.symm)).symm

include h in
theorem probe_code (p : Σ v,I v) (i : N.Kept p) (x : r.mode pin (pin p).1) :
    ⟪r.probe pin (pin p).1 (N.code p i),x⟫ = r.coord pin p x i := by
  rw [r.probe_dot,r.name_code h]
  rfl

end Toral
end Holant.Pauli.Sites

import Holant.PassageOperators

/-! The operator projection acts linearly on centered prices. On a
supported word the forward and backward projected coordinates agree. -/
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

open Mixing
variable {pin} (h : Aligned N.sides pin) {v : V} {i j : I v}

def transfer (hij : i ≠ j) :
    r.mode pin (pin ⟨v,j⟩).1 →ₗ[ℝ] r.mode pin (pin ⟨v,i⟩).1 where
  toFun x := (r.projection_image h hij x).choose
  map_add' x y := by
    apply r.op_inj h
    rw [(r.projection_image h hij (x + y)).choose_spec,map_add (r.op pin ⟨v,i⟩),
      (r.projection_image h hij x).choose_spec,(r.projection_image h hij y).choose_spec,
      map_add,map_add]
  map_smul' c x := by
    apply r.op_inj h
    rw [(r.projection_image h hij (c • x)).choose_spec,map_smul (r.op pin ⟨v,i⟩),RingHom.id_apply,
      (r.projection_image h hij x).choose_spec,map_smul,← Complex.coe_smul,
      map_smul,Complex.coe_smul]

theorem transfer_eq (hij : i ≠ j) (x : r.mode pin (pin ⟨v,j⟩).1) :
    r.op pin ⟨v,i⟩ (r.transfer h hij x) =
      project (N.rescaled r.c v) i j hij (r.op pin ⟨v,j⟩ x) :=
  (r.projection_image h hij x).choose_spec

theorem agree (hij : i ≠ j) (x : r.mode pin (pin ⟨v,j⟩).1) (z : r.tuples v) :
    r.coord pin ⟨v,i⟩ (r.transfer h hij x) (z.val i) =
    r.coord pin ⟨v,j⟩ (r.transfer h hij.symm (r.transfer h hij x)) (z.val j) := by
  have hm := (System.localChoice r.T v).within j (r.op_in h j x)
  have he := ((r.L.spot v).projects i j hij _ hm).2
  rw [← r.transfer_eq h hij x,← r.transfer_eq h hij.symm] at he
  have ht := congrArg (fun f => turn (System.localQ r.Q v) f z.val) he
  change turn _ (r.atOp v i (realRotate (r.Q ⟨v,i⟩) _)) _ =
    turn _ (r.atOp v j (realRotate (r.Q ⟨v,j⟩) _)) _ at ht
  simp only [atOp,slot_amplitude] at ht
  exact Complex.ofReal_inj.mp (mul_right_cancel₀ z.property ht)

include h in
theorem evaluated (i : I v) (x y : r.mode pin (pin ⟨v,i⟩).1) :
    (r.form pin (pin ⟨v,i⟩).1).inner x y =
      (star (r.atOp v i (r.op pin ⟨v,i⟩ x)) ⬝ᵥ r.atOp v i (r.op pin ⟨v,i⟩ y)).re := by
  rw [r.coord_inner h]
  exact (Complex.ofReal_re _).symm.trans
    (congrArg Complex.re (r.at_dot i (r.coord pin _ x) (r.coord pin _ y)).symm)

theorem paired_transfer (hij : i ≠ j)
    (x : r.mode pin (pin ⟨v,j⟩).1) (y : r.mode pin (pin ⟨v,i⟩).1) :
    (r.form pin (pin ⟨v,i⟩).1).inner (r.transfer h hij x) y =
      (r.form pin (pin ⟨v,j⟩).1).inner x (r.transfer h hij.symm y) := by
  rw [r.evaluated h,r.evaluated h,r.transfer_eq h,r.transfer_eq h,
    atOp,atOp,atOp,atOp,metric_symm,
    ← project_dot _ hij ((r.L.spot v).full i),
    ← project_dot _ hij.symm ((r.L.spot v).full j),metric_symm]

include h in
theorem singleton_zero (h0 : ¬∃ j, j ≠ i) (x : r.mode pin (pin ⟨v,i⟩).1) : x = 0 := by
  have hs := (r.L.spot v).lonely i h0
  apply r.coord_inj h ⟨v,i⟩
  rw [map_zero]
  funext a
  have he := r.coord_mean h ⟨v,i⟩ x
  have hh (b : N.Kept ⟨v,i⟩) :
      r.coord pin ⟨v,i⟩ x b = r.coord pin ⟨v,i⟩ x a :=
    congrArg _ (hs.elim b a)
  simp only [hh,← sum_mul] at he
  rw [r.freq_sum ⟨v,i⟩,one_mul] at he
  exact he

theorem visible (j : I v) (x : r.mode pin (pin ⟨v,j⟩).1) (hx : x ≠ 0) :
    ∃ (i : I v) (hij : i ≠ j), r.transfer h hij x ≠ 0 := by
  have hj : ∃ i, i ≠ j := by
    by_contra hn
    exact hx (r.singleton_zero h hn x)
  let L := System.localChoice r.T v
  let M := r.op pin ⟨v,j⟩ x
  let f := N.rescaled r.c v
  let K := fun i => N.Kept ⟨v,i⟩
  let O := Change.Bundle.one K
  obtain ⟨Y,_,hy,he⟩ := L.partners j hj M (r.op_in h j x)
  by_contra! hz
  have hzero (k : I v) : slot (O k) 0 f = 0 := by
    ext
    simp [Change.slot,Change.kernel]
  have z (i : I v) : star (slot (O i) (Y i) f) ⬝ᵥ slot (O j) M f = 0 := by
    by_cases hi : i = j
    · subst i
      rw [hy,hzero,star_zero,zero_dotProduct]
    have hh : project f i j hi M = 0 := (r.transfer_eq h hi x).symm.trans
      (by rw [hz i hi,map_zero])
    rw [project_dot f hi (L.site.full i),hh,hzero,dotProduct_zero]
  have en : star (slot (O j) M f) ⬝ᵥ slot (O j) M f = 0 := by
    change slot (O j) M f = _ at he
    nth_rw 1 [he]
    rw [star_sum,sum_dotProduct]
    exact sum_eq_zero fun i _ => z i
  have hm : M = 0 := by
    apply (slot_faithful (O j) f).mp (L.site.full j)
    change slot (O j) M f = slot (O j) 0 f
    rw [dotProduct_star_self_eq_zero.mp en]
    ext
    simp [Change.slot,Change.kernel]
  exact hx (r.op_inj h ⟨v,j⟩ (hm.trans (map_zero _).symm))

end Toral
end Holant.Pauli.Sites

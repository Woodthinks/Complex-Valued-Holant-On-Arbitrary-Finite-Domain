import Holant.DescentNormalize

/-! A packed orbit comparison gives the local change of coordinates
required for recovery. Comparing two nonzero pure tensor products
leaves one scalar per vertex and the product of these scalars is one. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Physical
open scoped Classical

variable {K C W D : Type} [Field K] [Fintype W] {I : W → Type}
  (pin : (Σ v, I v) ≃ C × Bool) {f g : Input K D I}

theorem local_of_pack_eq (h : pack pin f = pack pin g) (hn : pack pin f ≠ 0) :
    ∃ c : W → K, (∀ v, c v ≠ 0) ∧ (∏ v, c v) = 1 ∧ ∀ v z, g v z = c v * f v z := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  let a := layout pin D x
  have align (t : ∀ v, I v → D) : (∏ v, f v (t v)) = ∏ v, g v (t v) := by
    have e := congrFun h ((layout pin D).symm t)
    simpa only [pack, Equiv.apply_symm_apply] using e
  have hf : (∏ v, f v (a v)) ≠ 0 := hx
  have hg : (∏ v, g v (a v)) ≠ 0 := (align a) ▸ hf
  have nf (v : W) : f v (a v) ≠ 0 := Finset.prod_ne_zero_iff.mp hf v (Finset.mem_univ v)
  have ng (v : W) : g v (a v) ≠ 0 := Finset.prod_ne_zero_iff.mp hg v (Finset.mem_univ v)
  let c (v : W) := g v (a v) / f v (a v)
  refine ⟨c,fun v => div_ne_zero (ng v) (nf v),?_,?_⟩
  · change (∏ v, g v (a v) / f v (a v)) = 1
    rw [Finset.prod_div_distrib, ← align a, div_self hf]
  · intro v z
    let r (t : Input K D I) := ∏ w ∈ Finset.univ.erase v, t w (a w)
    have hn' : r g ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun w _ => ng w)
    have updated (t : Input K D I) (y : I v → D) :
        (∏ w, t w (Function.update a v y w)) = t v y * r t := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v),Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun w hw => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
    have base : f v (a v) * r f = g v (a v) * r g := by
      simpa only [Function.update_eq_self] using
        (updated f (a v)).symm.trans ((align _).trans (updated g (a v)))
    have repl : f v z * r f = g v z * r g :=
      (updated f z).symm.trans ((align _).trans (updated g z))
    have he : g v z * f v (a v) = g v (a v) * f v z := by
      apply mul_right_cancel₀ hn'
      calc
        _ = (g v z * r g) * f v (a v) := mul_right_comm _ _ _
        _ = (f v z * r f) * f v (a v) := by rw [repl]
        _ = f v z * (f v (a v) * r f) := by ac_rfl
        _ = (g v (a v) * f v z) * r g := by rw [base]; ac_rfl
    change g v z = (g v (a v) / f v (a v)) * f v z
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff (nf v)).mpr he

variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]

theorem local_of_pack_orbit (h : Packed.Orbit (pack pin f) (pack pin g)) (hn : pack pin f ≠ 0) :
    ∃ (u : Group K C D) (c : W → K), (∀ v, c v ≠ 0) ∧ (∏ v, c v) = 1 ∧
      ∀ v z, g v z = c v * Many.Local.act pin u f v z := by
  obtain ⟨u,hu⟩ := h
  rw [← pack_act] at hu
  obtain ⟨c,hc,hprod,hg⟩ := local_of_pack_eq pin hu (by rw [pack_act]; exact Packed.act_ne u hn)
  exact ⟨u,c,hc,hprod,hg⟩

end Holant.Channel.Filtration.Physical

namespace Holant.Oracle.Modular
open Channel.Filtration

variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}
  {G : Instance F} {k : Type} [Field k] {p : ℕ}
  {t : Physical.Input k D (ports G)}
  {normal : ∀ L : Type, [Field L] → Physical.Input L D (ports G) → Prop}

theorem Normalizes.local_frames (h : Normalizes normal t p)
    (hn : Physical.pack (Many.ends G) t ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p)
      (j : k →+* L) (w : Physical.Input L D (ports G)),
      normal L w ∧ ∃ (u : Physical.Group L (Many.Color G) D) (c : Fin G.vertices → L),
        (∀ v, c v ≠ 0) ∧ (∏ v, c v) = 1 ∧
        ∀ v z, j (t v z) = c v * Many.Local.act (Many.ends G) u w v z := by
  obtain ⟨L,field,closed,char,j,w,hw,hu⟩ := h
  have lift_eq : Packed.lift j (Physical.pack (Many.ends G) t) =
      Physical.pack (Many.ends G) (fun a b => j (t a b)) := by
    funext x
    exact map_prod j (fun a => t a (Physical.layout (Many.ends G) D x a)) _
  rw [lift_eq] at hu
  have hne : Physical.pack (Many.ends G) (fun a b => j (t a b)) ≠ 0 := by
    rw [← lift_eq]
    intro h0
    exact hn (funext fun x => j.injective ((congrFun h0 x).trans (map_zero j).symm))
  have hne' : Physical.pack (Many.ends G) w ≠ 0 := by
    obtain ⟨u,hg⟩ := hu
    rw [← hg]
    exact Packed.act_ne u hne
  exact ⟨L,field,closed,char,j,w,hw,Physical.local_of_pack_orbit _ hu.symm hne'⟩

end Holant.Oracle.Modular

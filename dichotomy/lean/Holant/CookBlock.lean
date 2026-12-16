import Holant.CookDirected

/-!
# Substituting fixed typed blocks

The two bijections record where the inputs and outputs go. A slot in
the left summand is internal, a slot in the right summand meets the
boundary. Thus products, tensor products, permutations and arbitrary
internal contractions share the same replacement operation.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed

variable {C L H W D : Type} {A B E : Bundle C}

structure Block (A B E : Bundle C) (W L : Type) where
  label : W → L
  entry : ∀ c, W × A.port c ≃ E.port c ⊕ B.port c
  exit : ∀ c, W × A.port c ≃ E.port c ⊕ B.port c

namespace Block

def coordinates (j : ∀ c, W × A.port c ≃ E.port c ⊕ B.port c)
    (z : State E D) (x : State B D) (w : W) : State A D :=
  fun c p => Sum.elim (z c) (x c) (j c (w,p))

def value [Fintype W] [Fintype C] [DecidableEq C] [Fintype D]
    (H : Block A B E W L) (T : L → Gate A D) : Gate B D :=
  Matrix.of fun x y => ∑ z : State E D, ∏ w, T (H.label w)
    (coordinates H.entry z x w) (coordinates H.exit z y w)

end Block

namespace Net
open Block

variable (G : Net B H) (K : H → Block A B E W L)

def splice (c : C) : Equiv.Perm (Fin G.n × (E.port c ⊕ B.port c)) where
  toFun p := match p.2 with
    | .inl e => (p.1,.inl e)
    | .inr b => ((G.wire c (p.1,b)).1,.inr (G.wire c (p.1,b)).2)
  invFun p := match p.2 with
    | .inl e => (p.1,.inl e)
    | .inr b => (((G.wire c).symm (p.1,b)).1,.inr ((G.wire c).symm (p.1,b)).2)
  left_inv := by rintro ⟨i,e|b⟩ <;> simp
  right_inv := by rintro ⟨i,e|b⟩ <;> simp

def internalMap (c : C) (m : H → W × A.port c ≃ E.port c ⊕ B.port c) :
    (Fin G.n × W) × A.port c ≃ Fin G.n × (E.port c ⊕ B.port c) where
  toFun z := (z.1.1, m (G.label z.1.1) (z.1.2,z.2))
  invFun z := let u := (m (G.label z.1)).symm z.2
              ((z.1,u.1),u.2)
  left_inv := by rintro ⟨⟨i,w⟩,p⟩; simp
  right_inv := by rintro ⟨i,p⟩; simp

variable [Fintype W]

def site (n : ℕ) (W : Type) [Fintype W] :
    Fin n × W ≃ Fin (n * Fintype.card W) :=
  ((Equiv.refl _).prodCongr (Fintype.equivFin W)).trans finProdFinEquiv

abbrev substitute : Net A L where
  n := G.n * Fintype.card W
  label i := let u := (site G.n W).symm i
             (K (G.label u.1)).label u.2
  wire c :=
    let j := (site G.n W).prodCongr (Equiv.refl (A.port c))
    let a := G.internalMap c (fun l => (K l).entry c)
    let b := G.internalMap c (fun l => (K l).exit c)
    (((j.symm.trans b).trans (G.splice c)).trans a.symm).trans j

theorem wire_sub (i : Fin G.n) (w : W) (c : C) (p : A.port c) :
    (G.substitute K).wire c (site G.n W (i,w),p) =
      let z := G.splice (E := E) c (i,(K (G.label i)).exit c (w,p))
      let q := ((K (G.label z.1)).entry c).symm z.2
      (site G.n W (z.1,q.1),q.2) := by
  simp only [substitute,Equiv.trans_apply,Equiv.prodCongr_symm,Equiv.prodCongr_apply,
    Prod.map_apply,Equiv.refl_symm,Equiv.refl_apply,Equiv.symm_apply_apply]
  rfl

def packState (x : Fin G.n → State B D) (z : Fin G.n → State E D)
    (j : Fin (G.n * Fintype.card W)) : State A D :=
  let i := (site G.n W).symm j
  coordinates (K (G.label i.1)).entry (z i.1) (x i.1) i.2

def atSlot (u : Fin (G.n * Fintype.card W) → State A D) (i : Fin G.n)
    (c : C) (p : E.port c ⊕ B.port c) : D :=
  let q := ((K (G.label i)).entry c).symm p
  u (site G.n W (i,q.1)) c q.2

theorem at_pack (x : Fin G.n → State B D) (z : Fin G.n → State E D)
    (i : Fin G.n) (c : C) (p : E.port c ⊕ B.port c) :
    G.atSlot K (G.packState K x z) i c p = Sum.elim (z i c) (x i c) p := by
  simp [atSlot,packState,coordinates]

def packing (D : Type) :
    (Fin G.n → State B D) × (Fin G.n → State E D) ≃
      (Fin (G.n * Fintype.card W) → State A D) where
  toFun t := G.packState K t.1 t.2
  invFun u :=
    (fun i c p => G.atSlot K u i c (.inr p), fun i c p => G.atSlot K u i c (.inl p))
  left_inv t := by simp [at_pack]
  right_inv u := by
    funext j c p
    obtain ⟨⟨i,w⟩,rfl⟩ := (site G.n W).surjective j
    simp only [packState,Equiv.symm_apply_apply,coordinates]
    cases e : (K (G.label i)).entry c (w,p) <;>
      simp only [Sum.elim_inl,Sum.elim_inr] <;> simp [atSlot,← e]

theorem output_pack (x : Fin G.n → State B D) (z : Fin G.n → State E D)
    (i : Fin G.n) (w : W) :
    (G.substitute K).output (G.packState K x z) (site G.n W (i,w)) =
      coordinates (K (G.label i)).exit (z i) (G.output x i) w := by
  funext c p
  rw [output,wire_sub]
  change G.atSlot K (G.packState K x z)
    (G.splice c (i,(K (G.label i)).exit c (w,p))).1 c
    (G.splice c (i,(K (G.label i)).exit c (w,p))).2 = _
  rw [at_pack]
  unfold coordinates
  cases (K (G.label i)).exit c (w,p) <;> rfl

variable [Fintype C] [DecidableEq C] [Fintype D]

theorem value_substitute (T : L → Gate A D) :
    (G.substitute K).value T = G.value (fun l => (K l).value T) := by
  unfold value
  rw [← (G.packing K D).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Block.value,Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← (site G.n W).prod_comp, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro w _
  simp only [packing,Equiv.coe_fn_mk,output_pack]
  simp [packState]

end Net
end Holant.Cook.Directed

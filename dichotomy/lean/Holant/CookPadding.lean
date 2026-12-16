import Holant.CookIdentity

/-!
# Padding fixed diagrams

At every new site we place an identity and loop each of its wires back to
itself. All new variables are free, so the resulting scalar is explicit.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Bundle

variable {C D W U : Type} {A B E H : Bundle C}

def Bundle.many (A : Bundle C) (U : Type) [Fintype U] [DecidableEq U] : Bundle C where
  port c := U × A.port c

namespace Block

def reindex {L : Type} (j : Block A B E W L) (d : W ≃ U) (f : Match E H) :
    Block A B H U L where
  label u := j.label (d.symm u)
  entry c := (((d.symm).prodCongr (Equiv.refl _)).trans (j.entry c)).trans
    (Equiv.sumCongr (f c) (Equiv.refl _))
  exit c := (((d.symm).prodCongr (Equiv.refl _)).trans (j.exit c)).trans
    (Equiv.sumCongr (f c) (Equiv.refl _))

variable [Fintype C] [DecidableEq C] [Fintype D] [Fintype W] [Fintype U]

theorem reindex_value {L : Type} (j : Block A B E W L) (d : W ≃ U) (f : Match E H)
    (T : L → Gate A D) : (j.reindex d f).value T = j.value T := by
  ext x y
  refine Fintype.sum_equiv (pull (D := D) f) _ _ ?_
  intro z
  refine Fintype.prod_equiv d.symm _ _ ?_
  intro u
  have co (p : ∀ c, W × A.port c ≃ E.port c ⊕ B.port c) (b : State B D) :
      coordinates (fun c => (((d.symm).prodCongr (Equiv.refl _)).trans (p c)).trans
        (Equiv.sumCongr (f c) (Equiv.refl _))) z b u =
      coordinates p (pull f z) b (d.symm u) := by
    funext c i
    simp only [coordinates,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply]
    cases p c (d.symm u,i) <;> rfl
  simp only [reindex,co]

variable [DecidableEq U]

def extra (U : Type) [Fintype U] [DecidableEq U]
    (p : ∀ c, W × A.port c ≃ E.port c ⊕ B.port c) (c : C) :
    (W ⊕ U) × A.port c ≃ (E.join (A.many U)).port c ⊕ B.port c :=
  ((((Equiv.sumProdDistrib W U (A.port c)).trans ((p c).sumCongr (Equiv.refl _))).trans
    (Equiv.sumAssoc _ _ _)).trans
    ((Equiv.refl _).sumCongr (Equiv.sumComm _ _))).trans (Equiv.sumAssoc _ _ _).symm

omit [Fintype C] [DecidableEq C] [Fintype D] [Fintype W] in
theorem extra_old (p : ∀ c, W × A.port c ≃ E.port c ⊕ B.port c) (z : State E D)
    (v : State (A.many U) D) (x : State B D) (w : W) :
    coordinates (extra U p) (merge z v) x (.inl w) = coordinates p z x w := by
  funext c i
  change Sum.elim (merge z v c) (x c) ((Equiv.sumAssoc (E.port c) (U × A.port c) (B.port c)).symm
    (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)) ((Equiv.sumAssoc _ _ _) (.inl (p c (w,i)))))) =
      Sum.elim (z c) (x c) (p c (w,i))
  cases p c (w,i) <;> rfl

omit [Fintype C] [DecidableEq C] [Fintype D] [Fintype W] in
theorem extra_new (p : ∀ c, W × A.port c ≃ E.port c ⊕ B.port c) (z : State E D)
    (v : State (A.many U) D) (x : State B D) (u : U) :
    coordinates (extra U p) (merge z v) x (.inr u) = (fun c i => v c (u,i)) := rfl

variable [DecidableEq D]

def pad (U : Type) [Fintype U] [DecidableEq U] (j : Block A B E W (Gate A D)) :
    Block A B (E.join (A.many U)) (W ⊕ U) (Gate A D) where
  label := Sum.elim j.label (fun _ => 1)
  entry := extra U j.entry
  exit := extra U j.exit

theorem pad_value (U : Type) [Fintype U] [DecidableEq U] (j : Block A B E W (Gate A D)) :
    (pad U j).value id = (Fintype.card (State (A.many U) D) : ℂ) • j.value id := by
  ext x y
  simp only [value,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  rw [← (separate E (A.many U) D).symm.sum_comp,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Fintype.prod_sum_type,pad,separate,Equiv.coe_fn_symm_mk,extra_old,extra_new,
    Sum.elim_inl,Sum.elim_inr,id_eq,Matrix.one_apply_eq,Finset.prod_const_one,mul_one]
  simp

end Block
end Holant.Cook.Directed

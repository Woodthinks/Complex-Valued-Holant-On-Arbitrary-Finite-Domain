import Framework.Letters

/-! Expansion of any ordinary wiring in a monomial cap basis. A summand
chooses one word at each vertex, including vertices on self-loops. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Holant.Framework.Letters
open Matrix Charge
variable {D I V E B L : Type} [Fintype D] [Fintype I] {r : L → ℕ}
variable (S : Letters D I) (G : Wiring r V E B)

abbrev Choice := (v : V) → Fin (r (G.label v)) → I

def pin (x : Choice G (I := I)) (p : (E × Bool) ⊕ B) : I :=
  Sigma.uncurry x (G.pin.symm p)

def endAt (x : Choice G (I := I)) (e : E) (b : Bool) := pin G x (.inl (e,b))
def outer (x : Choice G (I := I)) (b : B) := pin G x (.inr b)

variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype B]
variable (f : (i : L) → (Fin (r i) → D) → ℂ)

def gates (x : Choice G (I := I)) : ℂ :=
  ∏ v, S.read (x v) (f (G.label v))

def gains (x : Choice G (I := I)) : ℂ :=
  ∏ e, (S.Uᵀ*S.U) (endAt G x e false) (endAt G x e true)

omit [DecidableEq E] in
theorem pin_product (x : Choice G (I := I)) (u : E → D) (y : B → D) :
    (∏ v, S.word (x v) (G.port u y v)) =
      (∏ e, S.U (u e) (endAt G x e false) * S.U (u e) (endAt G x e true)) *
       S.word (outer G x) y := by
  let z (p : (E × Bool) ⊕ B) := S.U (Sum.elim (fun q => u q.1) y p) (pin G x p)
  have h := G.pin.prod_comp z
  rw [Fintype.prod_sigma,Fintype.prod_sum_type,Fintype.prod_prod_type] at h
  simp only [Fintype.prod_bool,z,pin,Equiv.symm_apply_apply] at h
  rw [show (∏ e, S.U (u e) (endAt G x e false) * S.U (u e) (endAt G x e true)) =
    ∏ e, S.U (u e) (endAt G x e true) * S.U (u e) (endAt G x e false)
    from Finset.prod_congr rfl (fun _ _ => mul_comm _ _)]
  exact h

theorem grouped (x : Choice G (I := I)) (y : B → D) :
    (∑ u : E → D, ∏ v, S.word (x v) (G.port u y v)) =
      S.gains G x * S.word (outer G x) y := by
  simp only [S.pin_product,← Finset.sum_mul,gains,Matrix.mul_apply,transpose_apply,
    Fintype.prod_sum]

omit [Fintype V] [Fintype E] [Fintype B] [DecidableEq E] in
theorem entry_sum (l : L) (z : Fin (r l) → D) :
    f l z=∑ x, S.read x (f l) * S.word x z := by
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun (S.expand (f l)).symm z

theorem summands [DecidableEq V] :
    G.eval f=∑ x : Choice G (I := I), (S.gates G f x * S.gains G x) • S.word (outer G x) := by
  classical
  funext y
  unfold Wiring.eval Wiring.term
  simp only [S.entry_sum f,Fintype.prod_sum,Finset.prod_mul_distrib,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum,S.grouped,mul_assoc]
  rfl

end Holant.Framework.Letters

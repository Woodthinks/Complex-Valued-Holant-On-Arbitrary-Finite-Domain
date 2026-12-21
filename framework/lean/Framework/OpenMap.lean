import Framework.WordExpansion
import Framework.Transfer

/-! Equivariance of all ordinary open wirings under the complex orthogonal group, with the same transpose convention as the closed holographic identity. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.Frames
open Letters Matrix

variable {I V E B D : Type} {r : I → ℕ} (G : Wiring r V E B)

def pack (t : (E → D) × (B → D)) : Choice G (I := D) := G.port t.1 t.2

theorem pack_pin (t : (E → D) × (B → D)) (p) :
    pin G (pack G t) p=Sum.elim (fun i => t.1 i.1) t.2 p := by
  unfold pin
  change Sum.elim (fun i => t.1 i.1) t.2 (G.pin (G.pin.symm p))=_
  rw [Equiv.apply_symm_apply]

theorem inject : Function.Injective (pack G (D := D)) := by
  intro x y h
  exact Prod.ext (funext fun e => by
    simpa [pack_pin] using congrArg (fun t => pin G t (.inl (e,false))) h)
    (funext fun i => by
    simpa [pack_pin] using congrArg (fun t => pin G t (.inr i)) h)

theorem consistent (t : Choice G (I := D))
    (k : ∀ e, endAt G t e false=endAt G t e true) : t ∈ Set.range (pack G) := by
  let u := fun e => endAt G t e false
  refine ⟨(u,outer G t),?_⟩
  have eq (p) : pin G (pack G (u,outer G t)) p=pin G t p := by
    rw [pack_pin]
    rcases p with ⟨i,_|_⟩|i
    · rfl
    · exact k i
    rfl
  funext v i
  have m := eq (G.pin ⟨v,i⟩)
  rw [pin,pin,Equiv.symm_apply_apply] at m
  exact m

variable [Fintype D] [DecidableEq D] {U : Matrix D D ℂ}
def gram (k : U*Uᵀ=1) : Letters D D where
  U := Uᵀ
  τ := id
  size := rfl
  inv := fun _ => rfl
  rule i j := by rw [transpose_transpose,k];simp [one_apply,eq_comm]

variable (k : U*Uᵀ=1) [Fintype V] [Fintype E] [Fintype B] [DecidableEq E]

omit [Fintype V] [Fintype B] [DecidableEq E] in
theorem supported {t : Choice G (I := D)} :
    (gram k).gains G t ≠ 0 ↔ t ∈ Set.range (pack G) := by
  constructor
  · intro h
    exact consistent G t (fun e =>
      ((gram k).rule _ _ |>.mp (Finset.prod_ne_zero_iff.mp h e (Finset.mem_univ _))).symm)
  rintro ⟨x,rfl⟩
  apply Finset.prod_ne_zero_iff.mpr
  intro e _
  apply ((gram k).rule _ _).mpr
  simp only [endAt,pack_pin];rfl

omit [Fintype V] [Fintype B] [DecidableEq E] in
theorem coequal (x : (E → D) × (B → D)) :
    (gram k).gains G (pack G x)=1 ∧ outer G (pack G x)=x.2 := by
  constructor
  · apply Finset.prod_eq_one
    intro i _
    simp [endAt,pack_pin,gram,k]
  · funext j;exact pack_pin G x (.inr j)

def act [DecidableEq B] (U : Matrix D D ℂ) (f : (B → D) → ℂ) (y : B → D) :=
  ∑ x, f x * ∏ i, U (x i) (y i)

include k in
theorem open_map [DecidableEq V] [DecidableEq B] (f : (i : I) → (Fin (r i) → D) → ℂ) :
    G.eval (Bond.change f U)=act U (G.eval f) := by
  classical
  funext y
  have t (i) (z) :
      Bond.change f U i z=∑ x, f i x*(gram k).word x z := rfl
  have q (w : Choice G (I := D)) : (∑ u, ∏ v, f (G.label v) (w v)*
      (gram k).word (w v) (G.port u y v)) =
      (∏ v, f (G.label v) (w v))*((gram k).gains G w * (gram k).word (outer G w) y) := by
    simp only [Finset.prod_mul_distrib,← Finset.mul_sum,(gram k).grouped]
  unfold Wiring.eval Wiring.term act
  simp only [t,Fintype.prod_sum]
  rw [Finset.sum_comm]
  simp only [q,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun x u => (∏ v, f (G.label v) (G.port u x v))*
    ∏ j, U (x j) (y j)),← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (pack G) (inject G) _ _ (fun w h => ?_) (fun w => ?_)
  · rw [not_ne_iff.mp (mt (supported G k).mp h),zero_mul,mul_zero]
  rw [(coequal G k w).1,(coequal G k w).2,one_mul]
  rfl

end Holant.Framework.Frames

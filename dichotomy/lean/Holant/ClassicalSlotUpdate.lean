import Holant.ClassicalSlotReplace

/-!
# Exchanges after a split

The product of the two child exchanges is the old exchange,
and exchanges on the other positions are unchanged. No additional
physical gate is required to expose the complementary child.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot

open Change

variable {X I A B C Z : Type} [Fintype X] [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  [Fintype A] [Fintype B] [Fintype C] [Fintype Z]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq Z]

def slide (A : Type) (e : Equiv.Perm (B × B)) : Equiv.Perm ((A × B) × (A × B)) where
  toFun x := ((x.1.1,(e (x.1.2,x.2.2)).1),(x.2.1,(e (x.1.2,x.2.2)).2))
  invFun x := ((x.1.1,(e.symm (x.1.2,x.2.2)).1),(x.2.1,(e.symm (x.1.2,x.2.2)).2))
  left_inv x := by simp
  right_inv x := by simp

omit [Fintype X] in
theorem transport (U : Matrix X A ℂ) (V : Matrix A C ℂ) (hv : V * Vᴴ = 1)
    (p : Equiv.Perm (A × A)) (q : Equiv.Perm (C × C))
    (h : flipGate p * (V ⊗ₖ V) = (V ⊗ₖ V) * flipGate q) :
    expand ((U * V) ⊗ₖ (U * V)) (flipGate q) =
    expand (U ⊗ₖ U) (flipGate p) := by
  have he : expand (V ⊗ₖ V) (flipGate q) = flipGate p := by
    rw [expand,← h,Matrix.mul_assoc,Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul,hv,Matrix.one_kronecker_one,Matrix.mul_one]
  rw [Matrix.mul_kronecker_mul,← expand_comp,he]

theorem move_left (V : Matrix A C ℂ) :
    let R := V ⊗ₖ (1 : Op B)
    flipGate (swapLeft A B) * (R ⊗ₖ R) = (R ⊗ₖ R) * flipGate (swapLeft C B) := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨x,u⟩,⟨y,v⟩⟩
  rw [flip_mul,mul_flip]
  simp [swapLeft]
  ring

theorem move_right (V : Matrix A C ℂ) (e : Equiv.Perm (B × B)) :
    let R := V ⊗ₖ (1 : Op B)
    flipGate (slide A e) * (R ⊗ₖ R) = (R ⊗ₖ R) * flipGate (slide C e) := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨x,u⟩,⟨y,v⟩⟩
  rw [flip_mul,mul_flip]
  have he : ((e (b,d)).1 = u ∧ (e (b,d)).2 = v) ↔
      (b = (e.symm (u,v)).1 ∧ d = (e.symm (u,v)).2) := by
    have hp : (e (b,d) = (u,v)) ↔ (b,d) = e.symm (u,v) := e.eq_symm_apply.symm
    exact Prod.ext_iff.symm.trans (hp.trans Prod.ext_iff)
  simp only [slide,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,Matrix.kronecker_apply,Matrix.one_apply,
    mul_ite,mul_one,mul_zero,ite_mul,zero_mul,← ite_and]
  exact if_congr (and_comm.trans (he.trans and_comm)) rfl rfl

variable (V : Matrix X (Config T) ℂ) (i : I) (W : Matrix (T i) (A × B) ℂ)

omit [DecidableEq A] [DecidableEq B] [∀ i, Nonempty (T i)] in
theorem extra_support (hw : W * Wᴴ = 1) :
    extra i W * (extra i W)ᴴ = 1 := by
  rw [extra,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hw,
    Matrix.conjTranspose_one,Matrix.mul_one,Matrix.one_kronecker_one]

omit [Fintype X] in
theorem both (hw : W * Wᴴ = 1) :
    exchange (replace V i W) {none,some none} = exchange V {i} := by
  have h : ∀ x, ((group T i A B).prodCongr (group T i A B))
      (swap (children T i A B) {none,some none} x) =
      swapLeft (A × B) (rest T i) (((group T i A B).prodCongr (group T i A B)) x) := by
    intro x
    simp [group,swap,swapLeft,Prod.map]
  rw [exchange_chart,exchange,replace,change _ _ _ _ h]
  exact transport _ _ (extra_support i W hw) _ _ (move_left W)

omit [Fintype X] in
theorem other (hw : W * Wᴴ = 1) (j : ({i}ᶜ : Finset I)) :
    exchange (replace V i W) {some (some j)} = exchange V {j.1} := by
  let e := swap (fun l : ({i}ᶜ : Finset I) => T l.1) {j}
  have h : ∀ x, ((group T i A B).prodCongr (group T i A B))
      (swap (children T i A B) {some (some j)} x) =
      slide (A × B) e (((group T i A B).prodCongr (group T i A B)) x) := by
    intro x
    simp [group,swap,e,slide,Prod.map]
    exact ⟨rfl,rfl⟩
  have h' : ∀ x, ((separate T i).symm.prodCongr (separate T i).symm)
      (slide (T i) e x) =
      swap T {j.1} (((separate T i).symm.prodCongr (separate T i).symm) x) := by
    intro x
    let l := separate T i
    obtain ⟨⟨x,y⟩,rfl⟩ := (l.prodCongr l).surjective x
    have h₀ : i ≠ j.1 := Ne.symm (by simpa only [Finset.mem_singleton] using Finset.mem_compl.mp j.2)
    have h₁ : (l.prodCongr l) (swap T {j.1} (x,y)) =
        slide (T i) e ((l.prodCongr l) (x,y)) := by
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · exact ite_eq_right (by simpa using h₀)
      · funext k
        simp [l,separate,swap,e,slide,Prod.map,Bundle.split,Bundle.view]
      · exact ite_eq_right (by simpa using h₀)
      funext k
      simp [l,separate,swap,e,slide,Prod.map,Bundle.split,Bundle.view]
    rw [← h₁]
    exact ((l.prodCongr l).symm_apply_apply _).trans
      (congrArg (swap T {j.1}) ((l.prodCongr l).symm_apply_apply _).symm)
  rw [exchange,exchange,replace,change _ _ _ _ h,← change _ _ _ _ h']
  exact transport _ _ (extra_support i W hw) _ _ (move_right W e)

end Slot

end Holant.Pauli


import Framework.CodeWiring
import Framework.Atoms
import Framework.SmallWords

/-! A coordinate permutation on half-edges descends to an ordinary
boundary symmetry when the two slots of each internal edge agree.
Nothing about planarity or simplicity of the graph is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Holant.Framework.BinaryCode
open Ports
variable {I V E B D : Type} {r : I → ℕ}

def act (p : Equiv.Perm D) (w : B → K) : Equiv.Perm (B → D) :=
  Equiv.piCongrRight (fun j => if w j=1 then p else Equiv.refl D)

theorem act_apply (p : Equiv.Perm D) (w : B → K) (x : B → D) (j : B) :
    act p w x j = if w j=1 then p (x j) else x j := by
  unfold act
  by_cases e : w j=1 <;> simp [Pi.map,Equiv.piCongrRight_apply,e]

theorem act_zero (p : Equiv.Perm D) (x : B → D) : act p 0 x=x := by
  funext j
  simp [act_apply]

theorem act_bits [DecidableEq B] (p : Equiv.Perm D) (s : Finset B) (x : B → D) (j : B) :
    act p (bits s) x j = if j ∈ s then p (x j) else x j := by
  by_cases h : j ∈ s <;> simp [act_apply,bits_val,h]

variable (G : Wiring r V E B) (f : (i : I) → (Fin (r i) → D) → ℂ)

theorem port_map {D' : Type} (p : D → D') (u : E → D) (x : B → D) (v : V) :
    G.port (p ∘ u) (p ∘ x) v = p ∘ G.port u x v := by
  funext j
  simp only [Wiring.port,Function.comp_apply]
  cases G.pin ⟨v,j⟩ <;> rfl

theorem port_mul (u z : E → K) (x y : B → K) (v : V) :
    G.port (u*z) (x*y) v = G.port u x v * G.port z y v := by
  funext j
  simp only [Wiring.port,Pi.mul_apply]
  cases G.pin ⟨v,j⟩ <;> rfl

theorem port_act (p : Equiv.Perm D) (u : E → K) (x : B → K) (z : E → D) (y : B → D) (v : V) :
    G.port (act p u z) (act p x y) v = act p (G.port u x v) (G.port z y v) := by
  funext j
  rw [act_apply]
  unfold Wiring.port
  cases G.pin ⟨v,j⟩ <;> exact act_apply _ _ _ _

variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype D]

theorem term_exists {x : B → D} (h : G.eval f x ≠ 0) :
    ∃ u, ∀ v, f (G.label v) (G.port u x v) ≠ 0 := by
  obtain ⟨u,_,t⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨u,fun v => Finset.prod_ne_zero_iff.mp t v (Finset.mem_univ _)⟩

theorem symmetry (p : Equiv.Perm D) {u : E → K} {x : B → K}
    (h : ∀ v z, f (G.label v) (act p (G.port u x v) z)=f (G.label v) z) (y : B → D) :
    G.eval f (act p x y) = G.eval f y := by
  symm
  apply Fintype.sum_equiv (act p u)
  intro t
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [port_act,h]

variable [DecidableEq B]

omit [Fintype D] in
theorem sep_of_replace (s : Finset B) (g : Table B D)
    (h : ∀ x y, g x ≠ 0 → g y ≠ 0 → g (paste s x y) = g y) : Sep g s := by
  have step (x y) (n : g x*g y ≠ 0) : g x*g y = g (paste s x y)*g (paste s y x) := by
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp n
    rw [h _ _ a b,h _ _ b a,mul_comm]
  intro x y
  by_cases a : g x*g y=0
  · by_cases b : g (paste s x y)*g (paste s y x)=0
    · exact a.trans b.symm
    have e (x y : B → D) : paste s (paste s x y) (paste s y x) = x := by
      funext j; by_cases z : j ∈ s <;> simp [paste,z]
    simpa only [e] using (step _ _ b).symm
  exact step _ _ a

end Holant.Framework.BinaryCode

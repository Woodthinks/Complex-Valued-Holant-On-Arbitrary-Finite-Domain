import Framework.Switch
import Framework.Weyl

/-! Translated binary supports with a linear phase. A single boundary
code works for every binary coordinate of the state field. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.BinaryCode
open Ports
variable {A I B E V D : Type} [Field D] {r : I → ℕ}
variable {ψ : AddChar D ℂ}

def move (w : A → K) (a : D) (x : A → D) := fun j => x j + if w j=1 then a else 0

structure Law (ψ : AddChar D ℂ) (C : Code A) (g : Table A D) : Prop where
  diff : ∀ x y, g x ≠ 0 → g y ≠ 0 → ∀ π : D →+ K, π ∘ (x-y) ∈ C
  phase : ∀ w ∈ C, ∃ b : D, ∀ a x, g (move w a x)=ψ (b*a) * g x

theorem separate [CharP D 2] {a b : D} (h : ∀ π : D →+ K, π a=π b) : a=b := by
  let _ : Algebra K D := ZMod.algebra D 2
  by_contra ne
  obtain ⟨π,t⟩ := Module.Projective.exists_dual_ne_zero K (sub_ne_zero.mpr ne)
  exact t (by rw [map_sub,sub_eq_zero];exact h π.toAddMonoidHom)

theorem sum_char (u : A → D) (s : Finset A) :
    ψ (∑ i ∈ s, u i) = ∏ i ∈ s, ψ (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ψ.map_zero_eq_one]
  | insert i s n h => rw [Finset.sum_insert n,Finset.prod_insert n,ψ.map_add_eq_mul,h]

theorem translation (w : A → K) (a : D) : ∃ p : Equiv.Perm (A → D), ∀ x, p x=move w a x :=
  ⟨Equiv.addRight (fun i => if w i=1 then a else 0),fun _ => rfl⟩

variable (G : Wiring r V E B)
variable (L : (i : I) → Code (Fin (r i))) (f : (i : I) → (Fin (r i) → D) → ℂ)

theorem port_move (u : E → K) (w : B → K) (a : D) (t : E → D) (x : B → D) (v : V) :
    G.port (move u a t) (move w a x) v = move (G.port u w v) a (G.port t x v) := by
  funext i
  have k (z : Site E B) :
      Sum.elim (fun p => move u a t p.1) (move w a x) z =
        Sum.elim (fun p => t p.1) x z + if join u w z=1 then a else 0 := by
    cases z <;> rfl
  exact k (G.pin ⟨v,i⟩)

theorem port_diff (π : D →+ K) (u t : E → D) (x y : B → D) (v : V) :
    G.port (π ∘ (u-t)) (π ∘ (x-y)) v = π ∘ (G.port u x v - G.port t y v) := by
  funext i
  simp only [Wiring.port,Pi.sub_apply,Function.comp_apply]
  cases G.pin ⟨v,i⟩ <;> rfl

variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype D]

theorem closed (h : ∀ i, Law ψ (L i) (f i)) : Law ψ (boundary G L) (G.eval f) := by
  constructor
  · intro x y b c π
    obtain ⟨u,e⟩ := term_exists G f b
    obtain ⟨t,g⟩ := term_exists G f c
    refine (member G L).mpr ⟨π ∘ (u-t),fun v => ?_⟩
    rw [port_diff]
    exact (h _).diff _ _ (e v) (g v) _
  intro w m
  obtain ⟨u,k⟩ := (member G L).mp m
  choose b hb using fun v => (h _).phase _ (k v)
  refine ⟨∑ v, b v, fun a x => ?_⟩
  obtain ⟨p,e⟩ := translation u a
  unfold Wiring.eval
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv p _ _ fun t => ?_
  rw [e,Finset.sum_mul,sum_char]
  unfold Wiring.term
  simp only [port_move,hb,Finset.prod_mul_distrib]

end Holant.Framework.BinaryCode

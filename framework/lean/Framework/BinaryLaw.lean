import Framework.FourWiring

/-! Two Boolean boundary assignments that lift through pair constraints with pins are either equal or both constant. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace Holant.Framework.Examples
open BinaryCode Structure Matrix

variable {I V E B : Type} {d : I → ℕ} (G : Wiring d V E B)
variable (f : (i : I) → (Fin (d i) → K) → ℕ)

theorem plus_port (u t : E → K) (x y : B → K) (v : V) :
    G.port (u+t) (x+y) v=G.port u x v+G.port t y v := by
  funext j
  simp only [Wiring.port,Pi.add_apply]
  cases G.pin ⟨v,j⟩ <;> rfl

theorem constant_port (a : K) (v : V) :
    G.port (fun _ => a) (fun _ => a) v=fun _ => a := by
  funext j
  simp only [Wiring.port]
  cases G.pin ⟨v,j⟩ <;> rfl

variable [Fintype V] [Fintype E] [DecidableEq E]

theorem has_lift {x : B → K} (n : G.eval f x ≠ 0) :
    ∃ u, ∀ v, f (G.label v) (G.port u x v) ≠ 0 := by
  obtain ⟨u,_,t⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  exact ⟨u,fun v => Finset.prod_ne_zero_iff.mp t v (Finset.mem_univ _)⟩

theorem constant_lift (a : K)
    (h : ∀ v, f (G.label v) (fun _ => a) ≠ 0) : G.eval f (fun _ => a) ≠ 0 := by
  apply Nat.ne_of_gt
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨fun _ => a,Finset.mem_univ _,Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr ?_)⟩
  intro v _
  rw [constant_port]
  exact h v

theorem invariant_shift (u : E → K) (x y : B → K)
    (h : ∀ v z, f (G.label v) (z+G.port u y v)=f (G.label v) z) :
    G.eval f (x+y)=G.eval f x := by
  symm
  apply Fintype.sum_equiv (Equiv.addRight u)
  intro t
  refine Finset.prod_congr rfl fun v _ => ?_
  change _ = f _ (G.port (t+u) (x+y) v)
  rw [plus_port,h]

def Coherent {n : ℕ} (w : (Fin n → K) → ℕ) : Prop :=
  ∀ x y, w x ≠ 0 → w y ≠ 0 → x ⬝ᵥ (x+y)=0

def Affine {n : ℕ} (w : (Fin n → K) → ℕ) : Prop :=
  ∀ x y, w x ≠ 0 → w y ≠ 0 → ∀ z, w (z+(x+y))=w z

theorem independent [Fintype B] (h : ∀ v, Coherent (f (G.label v))) {x y : B → K}
    (nx : G.eval f x ≠ 0) (ny : G.eval f y ≠ 0) : x ⬝ᵥ (x+y)=0 := by
  obtain ⟨u,a⟩ := has_lift G f nx
  obtain ⟨t,b⟩ := has_lift G f ny
  have e := split_dot G (join u x) (join (u+t) (x+y))
  have z (v) : read G (join u x) v ⬝ᵥ read G (join (u+t) (x+y)) v=0 := by
    change G.port u x v ⬝ᵥ G.port (u+t) (x+y) v=0
    rw [plus_port]
    exact h v _ _ (a v) (b v)
  rw [Fintype.sum_eq_zero _ z,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type] at e
  have q (i) : (∑ j, join u x (.inl (i,j))*join (u+t) (x+y) (.inl (i,j)))=0 := by
    rw [Fintype.sum_bool];exact CharTwo.add_self_eq_zero _
  rw [Fintype.sum_eq_zero _ q,zero_add] at e
  exact e

theorem transport (h : ∀ v, Affine (f (G.label v))) {x y : B → K}
    (nx : G.eval f x ≠ 0) (ny : G.eval f y ≠ 0) : G.eval f y=G.eval f x := by
  obtain ⟨u,a⟩ := has_lift G f nx
  obtain ⟨t,b⟩ := has_lift G f ny
  have p := invariant_shift G f (u+t) x (x+y) (fun v z => by
    rw [plus_port];exact h v _ _ (a v) (b v) z)
  rwa [← add_assoc,show x+x=0 by ext;exact CharTwo.add_self_eq_zero _,zero_add] at p

theorem distinct_const (x y : Bool → K)
    (a : x ⬝ᵥ (x+y)=0) (b : y ⬝ᵥ (y+x)=0) (n : x ≠ y) : x false=x true := by
  revert x y
  decide

end Holant.Framework.Examples

import Holant.CookPool

/-!
# Signed ports

Reversing a port exchanges its row and column coordinates. In the
directed network it also changes the colour of the wire. Splitting
every colour by sign keeps the induced wiring a permutation.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed

variable {C D L : Type} {A : Bundle C}

def flip (b : ∀ c, A.port c → Bool) (x y : State A D) : State A D :=
  fun c i => if b c i then y c i else x c i

def reversePorts (b : ∀ c, A.port c → Bool) (M : Gate A D) : Gate A D :=
  Matrix.of fun x y => M (flip b x y) (flip b y x)

theorem reverse_twice (b : ∀ c, A.port c → Bool) (M : Gate A D) :
    reversePorts b (reversePorts b M) = M := by
  have r (x y : State A D) : flip b (flip b x y) (flip b y x) = x := by
    funext c p
    cases e : b c p <;> simp [flip,e]
  ext x y
  simp [reversePorts,r]

def signedBundle (A : Bundle C) (b : ∀ c, A.port c → Bool) : Bundle (C × Bool) where
  port k := {i : A.port k.1 // b k.1 i = k.2}

def ungroup (A : Bundle C) (b : ∀ c, A.port c → Bool) (D : Type) :
    State (signedBundle A b) D ≃ State A D where
  toFun x c i := x (c,b c i) ⟨i,rfl⟩
  invFun y k i := y k.1 i.val
  left_inv := by
    intro x
    funext ⟨c,u⟩ q
    change {i : A.port c // b c i = u} at q
    obtain ⟨p,hp⟩ := q
    subst u
    rfl
  right_inv _ := rfl

def signedGate (A : Bundle C) (b : ∀ c, A.port c → Bool)
    (M : Gate A D) : Gate (signedBundle A b) D :=
  (reversePorts b M).submatrix (ungroup A b D) (ungroup A b D)

theorem signed_one [Fintype C] [DecidableEq C] [DecidableEq D]
    (A : Bundle C) (b : ∀ c, A.port c → Bool) :
    signedGate A b (1 : Gate A D) = 1 := by
  have h (x y : State A D) : flip b x y = flip b y x ↔ x = y := by
    constructor
    · intro e
      funext c p
      have u := congrFun (congrFun e c) p
      cases t : b c p
      · simpa [flip,t] using u
      · simpa [flip,t] using u.symm
    · rintro rfl
      rfl
  ext x y
  simp [signedGate,reversePorts,Matrix.one_apply,h]

namespace Net
variable (A : Bundle C) (b : ∀ c, A.port c → Bool)

def splitWire (c : C) (n : ℕ) :
    Fin n × A.port c ≃ (u : Bool) × Fin n × (signedBundle A b).port (c,u) where
  toFun t := ⟨b c t.2,t.1,⟨t.2,rfl⟩⟩
  invFun t := (t.2.1,t.2.2.val)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨u,i,q⟩
    change {p : A.port c // b c p = u} at q
    obtain ⟨p,h⟩ := q
    subst u
    rfl

variable (G : Net (signedBundle A b) L)

def orient (k : C × Bool) : Equiv.Perm (Fin G.n × (signedBundle A b).port k) :=
  if k.2 then (G.wire k).symm else G.wire k

def unsigned : Net A L where
  n := G.n
  label := G.label
  wire c := ((splitWire A b c G.n).trans (Equiv.sigmaCongrRight
    (fun u => orient A b G (c,u)))).trans (splitWire A b c G.n).symm

theorem unsigned_wire (c : C) (i : Fin G.n) (p : A.port c) :
    (unsigned A b G).wire c (i,p) =
      let u := orient A b G (c,b c p) (i,⟨p,rfl⟩)
      (u.1,u.2.val) := rfl

def signedShift (D : Type) :
    Equiv.Perm (Fin G.n → State (signedBundle A b) D) where
  toFun x i k p := if k.2 then x (G.wire k (i,p)).1 k (G.wire k (i,p)).2 else x i k p
  invFun x i k p := if k.2 then x ((G.wire k).symm (i,p)).1 k ((G.wire k).symm (i,p)).2 else x i k p
  left_inv := by
    intro x
    funext i k p
    cases e : k.2 <;> simp [e]
  right_inv := by
    intro x
    funext i k p
    cases e : k.2 <;> simp [e]

def signedAssignment (D : Type) :
    (Fin G.n → State (signedBundle A b) D) ≃ (Fin G.n → State A D) :=
  (signedShift A b G D).trans ((Equiv.refl _).arrowCongr (ungroup A b D))

theorem signed_input (x : Fin G.n → State (signedBundle A b) D) (i : Fin G.n) :
    signedAssignment A b G D x i = flip b (ungroup A b D (x i)) (ungroup A b D (G.output x i)) :=
  rfl

theorem signed_output (x : Fin G.n → State (signedBundle A b) D) (i : Fin G.n) :
    (unsigned A b G).output (signedAssignment A b G D x) i =
      flip b (ungroup A b D (G.output x i)) (ungroup A b D (x i)) := by
  have h (k : C × Bool) (p : (signedBundle A b).port k) :
      let v := orient A b G k (i,p)
      signedAssignment A b G D x v.1 k.1 v.2.val =
        if k.2 then x i k p else G.output x i k p := by
    change (ungroup A b D (signedShift A b G D x (orient A b G k (i,p)).1)) k.1
      (orient A b G k (i,p)).2.val = _
    rw [show ∀ (z : State (signedBundle A b) D) (p : (signedBundle A b).port k),
        ungroup A b D z k.1 p.val = z k p from fun z q =>
          congrFun (congrFun ((ungroup A b D).symm_apply_apply z) k) q]
    cases e : k.2 <;> simp [signedShift,orient,e,output]
  funext c p
  exact h (c,b c p) ⟨p,rfl⟩

theorem signed_value [Fintype C] [DecidableEq C] [Fintype D] (T : L → Gate A D) :
    G.value (fun i => signedGate A b (T i)) = (unsigned A b G).value T := by
  refine Fintype.sum_equiv (signedAssignment A b G D) _ _ ?_
  intro x
  apply Finset.prod_congr rfl
  intro i _
  rw [signed_output,signed_input]
  rfl

end Net
end Holant.Cook.Directed

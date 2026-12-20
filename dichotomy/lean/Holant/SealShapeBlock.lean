import Holant.ShapeSite

/-! A two-colour block can be run on an ambient set of colours. The
bundle on a colour collects exactly the ports lying above that colour,
so no extra internal states are introduced. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Many.SealShape
open Cook.Directed

variable {C D W L : Type} [DecidableEq C] (e : Bool ↪ C)
  {A H E : Bundle Bool}

def extend (A : Bundle Bool) : Bundle C where
  port c := Σ b : {b : Bool // e b = c}, A.port b.val

def read (A : Bundle Bool) (D : Type) : State (extend e A) D ≃ State A D where
  toFun x b p := x (e b) ⟨⟨b,rfl⟩,p⟩
  invFun x _ p := x p.1.val p.2
  left_inv x := by
    funext c p
    obtain ⟨⟨b,h⟩,p⟩ := p
    subst c
    rfl
  right_inv _ := rfl

def gate (T : Gate A D) : Gate (extend e A) D :=
  T.submatrix (read e A D) (read e A D)

def join (A H : Bundle Bool) :
    Bundle.Match (extend e (A.join H)) ((extend e A).join (extend e H)) :=
  fun c => Equiv.sigmaSumDistrib (fun b : {b : Bool // e b = c} => A.port b.val)
    (fun b : {b : Bool // e b = c} => H.port b.val)

def copies (A : Bundle Bool) (W : Type) (c : C) :
    W × (extend e A).port c ≃ Σ b : {b : Bool // e b = c}, W × A.port b.val :=
  ⟨fun x => ⟨x.2.1,x.1,x.2.2⟩,fun x => (x.2.1,⟨x.1,x.2.2⟩),
    fun _ => rfl,fun _ => rfl⟩

def wire (p : ∀ b,W × A.port b ≃ E.port b ⊕ H.port b) (c : C) :
    W × (extend e A).port c ≃ (extend e E).port c ⊕ (extend e H).port c :=
  (copies e A W c).trans
    ((Equiv.sigmaCongrRight fun b : {b : Bool // e b = c} => p b.val).trans (join e E H c))

def block (J : Block A H E W L) : Block (extend e A) (extend e H) (extend e E) W L :=
  ⟨J.label,wire e J.entry,wire e J.exit⟩

theorem coordinates (p : ∀ b,W × A.port b ≃ E.port b ⊕ H.port b)
    (z : State (extend e E) D) (x : State (extend e H) D) (w : W) :
    read e A D (Block.coordinates (wire e p) z x w) =
      Block.coordinates p (read e E D z) (read e H D x) w := by
  funext b i
  change Sum.elim (z (e b)) (x (e b))
    (join e E H (e b) ⟨⟨b,rfl⟩,p b (w,i)⟩) =
      Sum.elim (read e E D z b) (read e H D x b) (p b (w,i))
  cases p b (w,i) <;> rfl

variable [Fintype C] [Fintype D]

theorem value [Fintype W] (J : Block A H E W L) (T : L → Gate A D) :
    (block e J).value (fun t => gate e (T t)) = gate e (J.value T) := by
  ext x y
  simp only [block,Block.value,gate,Matrix.of_apply,Matrix.submatrix_apply]
  apply Fintype.sum_equiv (read e E D)
  intro z
  simp only [coordinates]

theorem lift_shape {B : Bundle C} {S : Set (Gate B D)} {T : Set (Gate A D)}
    (access : ∀ G ∈ T,OpenCone S (extend e A) (gate e G))
    {N : Gate H D} (h : Shape T H N) : OpenCone S (extend e H) (gate e N) := by
  obtain ⟨W,hW,E,J,labels,rfl⟩ := h
  rw [← value e J id]
  exact OpenCone.block (block e J) _ (fun w => access _ (labels w))

end Holant.Many.SealShape

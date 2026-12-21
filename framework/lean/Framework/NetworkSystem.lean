import Framework.ActualSystems

/-! Closing arbitrary numbered networks follows from juxtaposition, reordering and a single cap. In particular, the closed-system definition matches the original diagram semantics. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace Holant.Framework.Systems
open Structure

def initial {v : ℕ} (a : Fin (v+1) → ℕ) :
    (Fin (a 0) ⊕ (Σ i : Fin v, Fin (a i.succ))) ≃ (Σ i : Fin (v+1), Fin (a i)) where
  toFun := Sum.elim (fun x => ⟨0,x⟩) (fun p => ⟨p.1.succ,p.2⟩)
  invFun p := Fin.cases (motive := fun i => Fin (a i) → _)
    Sum.inl (fun j x => Sum.inr ⟨j,x⟩) p.1 p.2
  left_inv := by rintro (p|⟨j,x⟩) <;> rfl
  right_inv := by rintro ⟨i,y⟩;cases i using Fin.cases <;> rfl

variable {D B : Type} [Fintype D] [DecidableEq D] (C : System D)

theorem all_inputs {v : ℕ} (a : Fin v → ℕ) (f : (i : Fin v) → Table D (Fin (a i)))
    (h : ∀ i, f i ∈ C.val (Fin (a i))) :
    (fun x => ∏ i, f i (fun j => x ⟨i,j⟩)) ∈ C.val (Σ i : Fin v,Fin (a i)) := by
  induction v with
  | zero => exact level_zero C _ _
  | succ n ih =>
    have p := C.property.rename (initial a)
      (C.property.times (h 0) (ih (a ∘ Fin.succ) (fun i => f i.succ) (fun i => h _)))
    convert p using 1
    funext x
    rw [Fin.prod_univ_succ]
    rfl

private def separate (n : ℕ) (B : Type) :
    ((Fin (n+1) × Bool) ⊕ B) ≃ (Bool ⊕ ((Fin n × Bool) ⊕ B)) where
  toFun
    | .inl (i,b) => Fin.cases (.inl b) (fun j => .inr (.inl (j,b))) i
    | .inr x => .inr (.inr x)
  invFun
    | .inl b => .inl (0,b)
    | .inr (.inl (j,b)) => .inl (j.succ,b)
    | .inr (.inr x) => .inr x
  left_inv := by
    rintro (⟨i,b⟩ | x)
    · cases i using Fin.cases <;> rfl
    · rfl
  right_inv := by rintro (b | ⟨i,b⟩ | x) <;> rfl

variable [Fintype B]

theorem glue {n : ℕ} {f : Table D ((Fin n × Bool) ⊕ B)} (h : f ∈ C.val _) :
    (fun x => ∑ u : Fin n → D, f (Sum.elim (fun p => u p.1) x)) ∈ C.val B := by
  induction n with
  | zero =>
    have z := C.property.rename (Equiv.emptySum (Fin 0 × Bool) B) h
    convert z using 1
    funext x
    rw [Fintype.sum_unique]
    apply congrArg f
    funext p
    rcases p with ⟨i,_⟩ | b
    · exact Fin.elim0 i
    · rfl
  | succ n ih =>
    have t := ih (C.property.close (C.property.rename (separate n B) h))
    convert t using 1
    funext x
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => D)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun d _ => congrArg f ?_
    funext p
    rcases p with ⟨i,b⟩ | j
    · cases i using Fin.cases <;> simp [Fin.consEquiv,separate]
    · rfl

theorem wiring {I : Type} {a : I → ℕ} {v e : ℕ} (G : Wiring a (Fin v) (Fin e) B)
    (f : ∀ i : I, Table D (Fin (a i))) (h : ∀ i, f i ∈ C.val _) :
    G.eval f ∈ C.val B :=
  glue C (C.property.rename G.pin (all_inputs C (a ∘ G.label)
    (fun i => f (G.label i)) (fun i => h (G.label i))))

end Holant.Framework.Systems

import Framework.Discrepancy

/-! Below the stated arity one resolved expansion gives a diagram in the old language with exactly the original boundary tensor, including its scalar. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Holant.Framework.Late.Axis
open Letters Slots
variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I] [DecidableEq D]
variable {S : Letters D I} (a : Axis S)
variable {V E B L : Type} [Fintype V] [Fintype E] [DecidableEq E] [Fintype B]
variable {r : L → ℕ} (G : Wiring r V E B)
variable (f : (l : L) → (Fin (r l) → D) → ℂ)

variable [DecidableEq V] {a G f} {F : Alphabet D} {n : ℕ}

omit [DecidableEq D] [DecidableEq I] in
theorem active_choice (S : Letters D I) (k : G.eval f ≠ 0) : ∃ x, active G f S x := by
  by_contra! l
  apply k
  rw [S.summands]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [show S.gates G f x*S.gains G x=0 from not_ne_iff.mp (l x),zero_smul]

variable (h : ∀ i, a.Allows F n (f i))
include h
theorem resolved (hn : 0<n) (m : ¬unresolved G f a) (k : G.eval f ≠ 0) :
    ∃ T : Diagram F B, T.eval=G.eval f := by
  obtain ⟨x,t⟩ := active_choice S k
  choose g b p q using fun v => (h _).resolve hn _ (at_vertex t v)
  obtain ⟨T,l⟩ := Slots.instance_of G F g b
  refine ⟨T,?_⟩
  rw [l,S.summands,S.summands]
  apply Finset.sum_congr rfl
  intro y _
  change (S.gates (separate G) g y*S.gains G y) • S.word (outer G y) =
    (S.gates G f y*S.gains G y) • S.word (outer G y)
  by_cases o : active G f S y
  · have e (w) : S.read (y w) (g w)=S.read (y w) (f (G.label w)) :=
      q w _ (at_vertex o w) (by_contra fun d => m ⟨x,y,t,o,w,d⟩) (by_contra fun d => m ⟨y,x,o,t,w,d⟩)
    rw [show S.gates (separate G) g y=S.gates G f y from Finset.prod_congr rfl (fun w _ => e w)]
  have y0 : S.gates G f y*S.gains G y=0 := not_ne_iff.mp o
  have g0 : S.gates (separate G) g y*S.gains G y=0 := by
    by_contra z
    apply o
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun w i => ?_)) (right_ne_zero_of_mul z)
    exact p w _ (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul z) w i)
  rw [g0,y0]

theorem identical (b : Fintype.card B<n) (k : G.eval f ≠ 0) :
    ∃ T : Diagram F B, T.eval=G.eval f :=
  resolved h (Nat.zero_le _ |>.trans_lt b) (fun m => b.not_ge (wide h m)) k

theorem extremes (m : unresolved G f a) (b : Fintype.card B ≤ n) :
    ∃ u v : ℂ, G.eval f=u • (base (S := S) (B := B) a.u) + v • (base (S := S) a.v) := by
  classical
  let c x := S.gates G f x * S.gains G x
  let d x := outer G x=(fun _ => a.u)
  refine ⟨∑ x, if d x then c x else 0,∑ x, if d x then 0 else c x,?_⟩
  rw [S.summands,Finset.sum_smul,Finset.sum_smul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  change c x • _ = _
  by_cases k : c x=0
  · simp [k]
  by_cases e : d x
  · rw [ite_eq_left e,ite_eq_left e,zero_smul,add_zero,show outer G x=_ from e]
    rfl
  have v := (only h m b (z := x) k).resolve_left e
  rw [ite_eq_right e,ite_eq_right e,zero_smul,zero_add,v]
  rfl

end Holant.Framework.Late.Axis

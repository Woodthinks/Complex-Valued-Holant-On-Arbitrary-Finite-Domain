import Framework.Resolving

/-! Each available high word forces one coefficient at that vertex. The replacement introduces no new terms in the sum over the remaining graph. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Holant.Framework.Late.Axis
open Letters Slots
variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I] [DecidableEq D]
variable {S : Letters D I} (a : Axis S)

variable {m n : ℕ} {F : Alphabet D}

inductive Allows (F : Alphabet D) (n : ℕ) :
    {m : ℕ} → ((Fin m → D) → ℂ) → Prop
  | old {m : ℕ} {f : (Fin m → D) → ℂ} (h : Available F f) (q : a.quiet f) : Allows F n f
  | new (u : Available F (base (S := S) (B := Fin n) a.u))
      (v : Available F (base (S := S) (B := Fin n) a.v)) : Allows F n (a.high (Fin n))

variable {a} {f : (Fin m → D) → ℂ}

theorem Allows.cost (h : a.Allows F n f) (x y : Fin m → I)
    (p : S.read x f ≠ 0) (q : S.read y f ≠ 0) : a.diff x y=0 ∨ a.diff x y=n := by
  cases h with
  | old _ t => exact Or.inl (t _ _ p q)
  | new _ _ => simpa only [Fintype.card_fin] using a.possibilities _ _ p q

theorem Allows.resolve (h : a.Allows F n f) (hn : 0<n)
    (x : Fin m → I) (p : S.read x f ≠ 0) :
    ∃ g, Available F g ∧
      (∀ y : Fin m → I, S.read y g ≠ 0 → S.read y f ≠ 0) ∧
      (∀ y : Fin m → I, S.read y f ≠ 0 → a.diff x y=0 → a.diff y x=0 → S.read y g=S.read y f) := by
  cases h with
  | old v _ => exact ⟨_,v,fun _ => id,fun _ _ _ _ => rfl⟩
  | new u v =>
    have t : (fun _ : Fin m => a.u) ≠ fun _ => a.v :=
      fun e => a.ne (congrFun e ⟨0,hn⟩)
    have s : Available F (S.word x) ∧ S.read x (a.high (Fin m))=1 := by
      rcases (a.high_support _).mp p with rfl|rfl
      · exact ⟨u,by simp [high,base,S.delta,t]⟩
      · exact ⟨v,by simp [high,base,S.delta,t.symm]⟩
    refine ⟨_,s.1,fun y q => ?_,fun y q l r => ?_⟩
    · simp [S.delta] at q
      exact q.symm ▸ p
    · obtain rfl := a.decided _ _ p q l r
      rw [s.2,S.delta,ite_eq_left rfl]

end Holant.Framework.Late.Axis

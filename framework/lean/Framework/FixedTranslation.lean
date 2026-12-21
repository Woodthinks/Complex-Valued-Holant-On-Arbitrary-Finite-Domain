import Framework.WordMenu
import Framework.ZeroLabels

/-! Compose word packing with the common padding construction. The formula distinguishes sign components, target circles and word circles and keeps a separate bound for each. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing
open FixedLift

variable {D Q R : Type} [Fintype D] [Fintype Q] [Fintype R]
variable [DecidableEq D] [DecidableEq Q] [DecidableEq R]
variable {m r : ℕ} (F : Alphabet D) (s : Recipes (m := m) (r := r) F)
variable (e : SignLayer.Index (Option (Word D m)) R ≃ Q)

abbrev kept := Nonzero.trim (wordMenu F s)
abbrev packed := FixedLift.result (kept F s) r e

omit [DecidableEq Q] in
theorem stays_real (h : FixedLift.RealMenu F) : FixedLift.RealMenu (packed F s e) :=
  FixedLift.real _ _ e (Nonzero.real _ (real _ h))

theorem shape [Nonempty D] (h : 3≤r) (a : 0<m) : Protected r (packed F s e) := by
  have _ : Nonempty (Word D m) := ⟨single D a (Classical.arbitrary D)⟩
  exact guard _ _ e (Nonzero.bounded _ (width F s h)) (Nonzero.valid _)

theorem forward (h : 3≤r) (a : 0<m) :
    ∃ N : ℕ, ∀ G : Instance F, Holant.partition G=0 ∨
      ∃ (H : Instance (packed F s e)) (c : ℕ), H.size ≤ N*G.size ∧ c ≤ H.size ∧
        Holant.partition G=Holant.partition H/(2:ℂ)^c := by
  obtain ⟨N,k⟩ := (composition F s a).1
  refine ⟨(4+2*r)*N,fun G => ?_⟩
  obtain ⟨J,w,b⟩ := k G
  rcases Nonzero.forward _ J with z|⟨X,u,v⟩
  · exact Or.inl (b.symm.trans z)
  obtain ⟨H,c,y,t,f⟩ := FixedLift.forward _ r e (Nonzero.bounded _ (width F s h)) X
  refine Or.inr ⟨H,c,?_,t,(v.trans b).symm.trans f⟩
  rw [mul_assoc]
  exact y.trans (Nat.mul_le_mul_left _ (u.le.trans w))

theorem reverse (a : 0<m) (H : Instance (packed F s e)) :
    Holant.partition H=0 ∨
      ∃ (G : Instance F) (n c t : ℕ), G.size ≤ m*H.size ∧ n+c ≤ H.size ∧ t ≤ H.size ∧
        Holant.partition H=(Fintype.card Q : ℂ)^n * ((2:ℂ)^c *
          ((Fintype.card (Word D m) : ℂ)^t * Holant.partition G)) := by
  rcases FixedLift.backward (kept F s) r e H with z|⟨X,n,c,u,v,w⟩
  · exact Or.inl z
  obtain ⟨J,j,f⟩ := Nonzero.backward _ X
  rcases (composition F s a).2 J with z|⟨G,t,b,k,y⟩
  · exact Or.inl (by rw [w,f,z,mul_zero,mul_zero])
  have r' := j.ge.trans u
  exact Or.inr ⟨G,n,c,t,b.trans (Nat.mul_le_mul_left _ r'),v,
    k.trans ((Nat.le_add_left _ _).trans r'),by rw [w,f,y]⟩

end Holant.Framework.Packing

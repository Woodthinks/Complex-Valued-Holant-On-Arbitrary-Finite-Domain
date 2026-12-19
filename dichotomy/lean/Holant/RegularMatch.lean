import Holant.RegularPlacement

/-! From local cycles of edge tests to separating weights on a regular cover. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Regular

open Physical Finset
open scoped Classical

variable {W C D K B : Type} {I : W → Type} [Field K] [∀ v, Fintype (I v)]
    (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D) (f : Input K D I)
    {H : C → Type} [∀ c, Fintype (H c)] (z : ∀ c, H c → D → ℝ)

abbrev Tags (H : C → Type) (v : W) := Tag (fun j : I v => H (edge pin v j))

def read (v : W) (r : I v → D) (a : Tags pin H v) :=
  z (edge pin v a.1) a.2 (r a.1)

def Cycles := ∀ v, ∃ s : Equiv.Perm (Tags pin H v),
  (∀ a, (s a).1 ≠ a.1) ∧
  ∀ r, f v r ≠ 0 → ∀ a, read pin z v r (s a) = read pin z v r a

def Tests := ∀ c i j, (∀ a, z c a i = z c a j) ↔ p c i = p c j

theorem sheets_separate (u : ∀ c, H c × Bool ↪ B) (h : Tests p z) :
    Distinguish p (fun c => sheet (u c) (z c)) := by
  intro c i j
  rw [← h]
  constructor
  · intro e a
    simpa only [sheet_pos] using e (u c (a,false))
  intro e t
  simp only [sheet,e]

theorem sheets_coherent (u : ∀ c, H c × Bool ↪ B) (e : ∀ v, Tags pin H v ↪ B)
    (h : Cycles pin f z) :
    ∃ σ, Coherent pin f σ (fun c => sheet (u c) (z c)) := by
  choose s hd hs using h
  let k := fun (v : W) (j : I v) => putTest (dual pin v) (e v) (s v) j
  have ex (a : Σ v, I v) : ∃ g : Equiv.Perm B,
      ∀ x, g (k a.1 a.2 x) = u (edge pin a.1 a.2) x :=
    Equiv.Perm.exists_extending_pair _ _
      (putTest_inj _ (e a.1) (s a.1) (hd a.1) a.2) (u _).injective
  choose g hg using ex
  let σ := fun b => g (pin.symm b)
  refine ⟨σ,?_⟩
  intro v r hr t
  refine Eq.trans ?_ (cycle_sum (e v) (s v) (read pin z v r) (hs v r hr) t)
  refine sum_congr rfl fun j _ => ?_
  apply signed_sheet (u (edge pin v j)) (z _) (r j) (σ (pin ⟨v,j⟩)) (dual pin v j)
    (fun a => e v ⟨j,a⟩) (fun a => e v (s v ⟨j,a⟩))
  dsimp only [σ]
  rw [Equiv.symm_apply_apply]
  exact hg ⟨v,j⟩

variable [Fintype C] [Fintype D]

theorem tests_cover (h : Tests p z) (g : Cycles pin f z) {m k : ℕ}
    (hm : ∀ c, Fintype.card (H c) ≤ m) (hk : ∀ v, Fintype.card (I v) ≤ k) :
    ∃ (Γ : Type) (_ : _root_.Group Γ) (_ : Fintype Γ) (σ : C × Bool → Γ),
      Fintype.card Γ = (max 2 k * m).factorial ∧
      Graded (pinUp pin σ) (fun c => p c.2) (copies Γ f) := by
  let n := max 2 k * m
  have he (v : W) : Fintype.card (Tags pin H v) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin,Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : I v, m := sum_le_sum fun j _ => hm _
      _ = Fintype.card (I v) * m := by simp
      _ ≤ n := Nat.mul_le_mul_right m ((hk v).trans (le_max_right 2 k))
  have hu (c : C) : Fintype.card (H c × Bool) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Nat.mul_comm]
    exact Nat.mul_le_mul (le_max_left 2 k) (hm c)
  let u := fun c => Classical.choice (Function.Embedding.nonempty_of_card_le (hu c))
  let e := fun v => Classical.choice (Function.Embedding.nonempty_of_card_le (he v))
  obtain ⟨σ,hσ⟩ := sheets_coherent pin f z u e g
  refine ⟨Equiv.Perm (Fin n),inferInstance,inferInstance,σ,?_,
    synchronized pin p f σ _ hσ (sheets_separate p z u h)⟩
  rw [Fintype.card_perm,Fintype.card_fin]

end Holant.Channel.Filtration.Regular

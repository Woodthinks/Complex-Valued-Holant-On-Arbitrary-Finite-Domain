import Holant.ChannelFlagAssembly

/-!
# Filtration estimates for the direct sum
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Controlled
namespace Sum

open Matrix Finset Link
open scoped Classical

variable {K D B : Type} [Field K] [Fintype D] [DecidableEq D]
    [Fintype B] [DecidableEq B] {X : B → Type}
    [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)]
    (e : (Σ b, X b) ≃ D)


def Inside {Y T : Type} (p : Y → T) (A : Matrix Y Y K) :=
  ∀ i j, A i j ≠ 0 → p i = p j

variable {u : D → ℝ} {v : ∀ b, X b → ℝ} {g : (Matrix D D K)ˣ} {q : Frames K X}

omit [Fintype B] [∀ b, DecidableEq (X b)] in
theorem forward {M : Matrix D D K} {A : Ops K X}
    (h : ∀ b, Down (v b) u (M * inc K (slot e b) * A b)) :
    Down (levels e v) u (M * glue e A) := by
  intro i j hz
  obtain ⟨⟨b,x⟩,rfl⟩ := e.surjective j
  change u i ≤ levels e v (slot e b x)
  rw [level_slot]
  apply h b i x
  rw [Matrix.mul_assoc,← glue_inc,← Matrix.mul_assoc,mul_inc]
  exact hz

omit [Fintype B] [∀ b, DecidableEq (X b)] in
theorem backward {M : Matrix D D K} {A : Ops K X}
    (h : ∀ b, Down u (v b) (A b * (inc K (slot e b))ᵀ * M)) :
    Down u (levels e v) (glue e A * M) := by
  intro i j hz
  obtain ⟨⟨b,x⟩,rfl⟩ := e.surjective i
  change levels e v (slot e b x) ≤ u j
  rw [level_slot]
  apply h b x j
  rw [← inc_glue,Matrix.mul_assoc,inc_mul]
  exact hz

theorem iso (hf : ∀ b, Down (v b) u (g.val * inc K (slot e b) * (q b).inv))
    (hb : ∀ b, Down u (v b) ((q b).val * (inc K (slot e b))ᵀ * g.inv)) :
    Triangular.Iso (levels e v) u (g * (sumFrame e q)⁻¹) :=
  ⟨forward e (A := fun b => (q b).inv) hf,backward e (A := fun b => (q b).val) hb⟩

omit [Fintype D] [DecidableEq D] [Fintype B] [∀ b, Fintype (X b)]
    [∀ b, DecidableEq (X b)] in
theorem stays {p : D → D} {A : Ops K X} (h : ∀ b, Inside (p ∘ slot e b) (A b)) :
    Fiber.Stays p (glue e A) := by
  intro i j hz
  obtain ⟨⟨b,x⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨c,y⟩,rfl⟩ := e.surjective j
  by_cases he : b = c
  · subst c
    exact h b x y (fun e₀ => hz ((same e A b x y).trans e₀))
  exact (hz (diff e A he x y)).elim

theorem respects {p : D → D} (h : ∀ b, InBlocks (p ∘ slot e b) (q b)) :
    Fiber.Preserves p (sumFrame e q) :=
  ⟨stays e (A := fun b => (q b).val) fun b => (h b).1,
   stays e (A := fun b => (q b).inv) fun b => (h b).2⟩

omit [Fintype D] [DecidableEq D] [Fintype B] [∀ b, Fintype (X b)]
    [∀ b, DecidableEq (X b)] in
theorem diagonal {A : Ops K X} (h : ∀ b, Down (v b) (v b) (A b)) :
    Down (levels e v) (levels e v) (glue e A) := by
  intro i j hz
  obtain ⟨⟨b,x⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨c,y⟩,rfl⟩ := e.surjective j
  by_cases he : b = c
  · subst c
    change levels e v (slot e b x) ≤ levels e v (slot e b y)
    rw [level_slot,level_slot]
    exact h b x y (fun e₀ => hz ((same e A b x y).trans e₀))
  exact (hz (diff e A he x y)).elim

theorem iso_sum (h : ∀ b, Triangular.Iso (v b) (v b) (q b)) :
    Triangular.Iso (levels e v) (levels e v) (sumFrame e q) :=
  ⟨diagonal e (A := fun b => (q b).val) fun b => (h b).1,
   diagonal e (A := fun b => (q b).inv) fun b => (h b).2⟩


end Sum
end Controlled
end Holant.Channel.Filtration
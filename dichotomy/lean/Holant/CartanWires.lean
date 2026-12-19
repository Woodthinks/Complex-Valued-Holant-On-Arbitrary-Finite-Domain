import Holant.CartanSpread

/-! Transposing all edges simultaneously. An orientation designates the
first end of every edge without excluding loops. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cartan.Network
open LinearMap Module Brackets
open scoped Classical
variable {W J : Type} {I : W → Type} {A : ∀ v, I v → Type}
    [∀ v i, AddCommGroup (A v i)] [∀ v i, Module ℝ (A v i)]
    {B : ∀ v i, Brackets (A v i)} {Q : ∀ v i, Form (A v i)}

abbrev Ports (A : ∀ v, I v → Type) := ∀ v i, A v i
abbrev At (A : ∀ v, I v → Type) (p : Σ v, I v) := A p.1 p.2
abbrev entry (x : Ports A) (p : Σ v, I v) := x p.1 p.2

def lie (B : ∀ v i, Brackets (A v i)) := product fun v => product (B v)

variable (s : J ⊕ J ≃ (Σ v, I v))

abbrev src (j : J) := s (.inl j)
abbrev dst (j : J) := s (.inr j)

structure Pairing (B : ∀ v i, Brackets (A v i)) (Q : ∀ v i, Form (A v i)) where
  swap : ∀ j, At A (src s j) ≃ₗ[ℝ] At A (dst s j)
  adj : ∀ j x y, (Q (dst s j).1 (dst s j).2).inner (swap j x) y =
    (Q (src s j).1 (src s j).2).inner x ((swap j).symm y)
  anti : ∀ j x y, swap j ((B (src s j).1 (src s j).2).op x y) =
    (B (dst s j).1 (dst s j).2).op (swap j y) (swap j x)

variable {s}
namespace Pairing
variable (P : Pairing s B Q)

omit [∀ v i, AddCommGroup (A v i)] [∀ v i, Module ℝ (A v i)] in
theorem by_ends {x y : Ports A}
    (l : ∀ j, entry x (src s j) = entry y (src s j))
    (r : ∀ j, entry x (dst s j) = entry y (dst s j)) : x = y := by
  have h (p : Σ v, I v) : entry x p = entry y p := by
    obtain ⟨j,rfl⟩ := s.surjective p
    cases j with
    | inl j => exact l j
    | inr j => exact r j
  exact funext fun v => funext fun i => h ⟨v,i⟩

def switchSide (x : Ports A) : ∀ k, At A (s k)
  | .inl j => (P.swap j).symm (entry x (dst s j))
  | .inr j => P.swap j (entry x (src s j))

def switch (x : Ports A) : Ports A :=
  fun v i => Equiv.piCongrLeft (At A) s (P.switchSide x) ⟨v,i⟩

theorem switch_at (x : Ports A) (k : J ⊕ J) :
    entry (P.switch x) (s k) = P.switchSide x k :=
  congrFun ((Equiv.piCongrLeft (At A) s).symm_apply_apply (P.switchSide x)) k

theorem at_src (x : Ports A) (j : J) :
    entry (P.switch x) (src s j) = (P.swap j).symm (entry x (dst s j)) := P.switch_at x (.inl j)

theorem at_dst (x : Ports A) (j : J) :
    entry (P.switch x) (dst s j) = P.swap j (entry x (src s j)) := P.switch_at x (.inr j)

def turn : Ports A →ₗ[ℝ] Ports A where
  toFun := P.switch
  map_add' x y := by
    apply by_ends (s := s)
    · intro j
      rw [P.at_src]
      exact ((P.swap j).symm.map_add _ _).trans (congrArg₂ (· + ·)
        (P.at_src x j).symm (P.at_src y j).symm)
    intro j
    rw [P.at_dst]
    exact ((P.swap j).map_add _ _).trans (congrArg₂ (· + ·)
      (P.at_dst x j).symm (P.at_dst y j).symm)
  map_smul' c x := by
    apply by_ends (s := s)
    · intro j
      rw [P.at_src]
      exact ((P.swap j).symm.map_smul c _).trans (congrArg (c • ·) (P.at_src x j).symm)
    intro j
    rw [P.at_dst]
    exact ((P.swap j).map_smul c _).trans (congrArg (c • ·) (P.at_dst x j).symm)

theorem invol (x : Ports A) : P.turn (P.turn x) = x := by
  change P.switch (P.switch x) = _
  apply by_ends (s := s)
  · intro j; rw [P.at_src,P.at_dst,LinearEquiv.symm_apply_apply]
  intro j; rw [P.at_dst,P.at_src,LinearEquiv.apply_symm_apply]

theorem reversal : (lie B).Reversal P.turn := by
  refine ⟨fun x y => ?_,by intro x y; rw [P.invol]⟩
  change P.switch _ = (lie B).op (P.switch y) (P.switch x)
  have he (p : Σ v, I v) : entry ((lie B).op (P.switch y) (P.switch x)) p =
      (B p.1 p.2).op (entry (P.switch y) p) (entry (P.switch x) p) := rfl
  apply by_ends (s := s)
  · intro j
    rw [he,P.at_src,P.at_src,P.at_src]
    apply (P.swap j).injective
    rw [LinearEquiv.apply_symm_apply,P.anti,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    rfl
  intro j
  rw [he,P.at_dst,P.at_dst,P.at_dst]
  exact P.anti _ _ _

end Pairing
end Holant.Cartan.Network

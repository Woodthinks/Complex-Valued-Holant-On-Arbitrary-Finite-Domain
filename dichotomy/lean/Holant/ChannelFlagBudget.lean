import Holant.ChannelFlagConcurrent

/-!
# Projective transport bounds through coverings

One may repeat a vertex tuple on many sheets. Each lifted path projects
to a path with the same matrix, and each registration witness lifts from
any sheet over its endpoint.
-/


set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Link

open Matrix Finset
open scoped Classical

variable {J K : Type} [Field K] {X : J → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

open Rigid

variable {L : Type} (τ : L → J)

def Form.place (A : Form K (fun j => X (τ j))) : Form K X where
  U := A.U
  R := A.R
  reg := fun i => τ (A.reg i)
  src := fun r => τ (A.src r)
  dst := fun r => τ (A.dst r)
  sign := A.sign
  a := A.a
  b := A.b
  f := A.f
  d := A.d
  flat := A.flat
  M := A.M
  N := A.N
  ns := A.ns

def Projects (E : Links K X) (Seed : J → Prop)
    (D : Links K (fun j => X (τ j))) (P : L → Prop) :=
  (∀ i j a b A, D i j a b A → E (τ i) (τ j) a b A) ∧
  (∀ i, Seed (τ i) → P i) ∧
  (∀ i j a b A, E i j a b A → ∀ l, τ l = j →
    ∃ k c d B, τ k = i ∧ D k l c d B) ∧
  (∀ i j a b A, E i j a b A → ∀ k, τ k = i →
    ∃ l c d B, τ l = j ∧ D k l c d B)

variable {τ} {E : Links K X} {Seed : J → Prop}
    {D : Links K (fun j => X (τ j))} {P : L → Prop}

theorem Projects.tether (h : Projects τ E Seed D P) {i : J} (hi : Tether E Seed i)
    (k : L) (hk : τ k = i) : Tether D P k := by
  induction hi generalizing k with
  | base t => exact .base (h.2.1 _ (hk.symm ▸ t))
  | arrive e _ ih =>
    obtain ⟨l,c,d,B,hl,he⟩ := h.2.2.1 _ _ _ _ _ e k hk
    exact .arrive he (ih _ hl)
  | depart e _ ih =>
    obtain ⟨l,c,d,B,hl,he⟩ := h.2.2.2 _ _ _ _ _ e k hk
    exact .depart he (ih _ hl)

theorem Projects.free (h : Projects τ E Seed D P) {k : L} (hk : ¬Tether D P k) :
    ¬Tether E Seed (τ k) := fun he => hk (h.tether he k rfl)

theorem Projects.walk (h : Projects τ E Seed D P) {k l : L} {M : Map K (X (τ k)) (X (τ l))}
    (hw : Walk (unbound D P) k l M) :
    Walk (unbound E Seed) (τ k) (τ l) M := by
  refine Walk.rec (E := unbound D P)
    (motive := fun i j B _ => Walk (unbound E Seed) (τ i) (τ j) B)
    (fun _ => .one _) ?_ (fun _ ih => .reverse ih) (fun _ _ h₁ h₂ => .product h₁ h₂) hw
  intro i j A e
  obtain ⟨hk,a,b,ha⟩ := e
  exact .step _ _ _ ⟨h.free hk,a,b,h.1 _ _ _ _ _ ha⟩

theorem Projects.limited (h : Projects τ E Seed D P) {N : ℕ}
    (hb : (paths (unbound E Seed)).Limited N) : (paths (unbound D P)).Limited N := by
  intro k l
  obtain ⟨s,hs,hm⟩ := hb (τ k) (τ l)
  exact ⟨s,hs,fun M e => hm M (h.walk e)⟩

theorem Projects.oriented (h : Projects τ E Seed D P)
    {s : J → Bool} (hs : Oriented E Seed s) : Oriented D P (s ∘ τ) :=
  fun _ _ _ _ _ e hk => hs _ _ _ _ _ (h.1 _ _ _ _ _ e) (h.free hk)


end Link
end Holant.Channel.Filtration
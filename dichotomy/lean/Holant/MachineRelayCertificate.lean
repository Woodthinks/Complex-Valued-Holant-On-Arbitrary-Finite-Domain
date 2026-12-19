import Holant.MachineRelayStep
import Holant.MachineRelayCut

/-!
# Conjugate frames for a family of all compatible branches

Changes of basis at a retained coordinate must agree for every
occurrence sharing that coordinate. A pure pair map has independent
endpoint changes, with reciprocal scalars allowed at the inverse.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly Oracle.Chart Relay
open scoped Kronecker Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {W : N.Selection} {f : ∀ v, Config (Local I B v) → ℂ}
  (F : W.Registering) (U : ∀ x : W.Point, (Op (SpaceAt x))ˣ)

def shifted (x : W.Point) (P : Relay.Label (SpaceAt x) ℂ) :=
  ∃ L, Lines F x L ∧ P = Stack.action (U x).val (U x).inv * L *
    Stack.action (U x).inv (U x).val

theorem shifted_iff (x : W.Point) (hx : W.witnessed x) (P : Relay.Label (SpaceAt x) ℂ) :
    shifted F U x P ↔ ∃ j, P = (packet F x hx).T.changed (U x).val (U x).inv j := by
  constructor
  · rintro ⟨_,⟨_,j,rfl⟩,rfl⟩
    exact ⟨j,rfl⟩
  rintro ⟨j,rfl⟩
  exact ⟨_,⟨hx,j,rfl⟩,rfl⟩

variable [∀ p, DecidableEq (B p)] [DecidableEq D] [Nonempty D]
  (ha : W.Agrees F) (H : Physical S)
  (avail : ∀ v, Available (N.P v) S (f v))
  {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

include H ha avail in
theorem Passage.changed (b : W.Passage f x y M) (hx : W.hit f x)
    {Z : Matrix (SpaceAt y) (SpaceAt x) ℂ} (hZ : M * Z = 1)
    {a c : ℂ} (e : a * c = 1) :
    ∀ P, shifted F U y P ↔ ∃ L, shifted F U x L ∧
      P = Relay.pass (a • ((U x).val * M * (U y).valᵀ))
        (c • ((U y).invᵀ * Z * (U x).inv)) L := by
  obtain ⟨Z',_,hz,hf⟩ := b.relay F ha H avail hx
  have he : Z = Z' := by rw [← Matrix.one_mul Z,← hz,Matrix.mul_assoc,hZ,Matrix.mul_one]
  subst Z'
  simp only [Relay.same _ _ _ e]
  intro P
  constructor
  · rintro ⟨L,hl,rfl⟩
    obtain ⟨T,ht,rfl⟩ := (hf L).mp hl
    exact ⟨_,⟨T,ht,rfl⟩,(pass_changed (U x).inv_val _ _ _).symm⟩
  rintro ⟨_,⟨T,ht,rfl⟩,rfl⟩
  exact ⟨_,(hf _).mpr ⟨T,ht,rfl⟩,pass_changed (U x).inv_val _ _ _⟩

variable {R K Ω : Type} [CommRing R] [Field K] [Field Ω]
  {u : R →+* ℂ} {ρ : R →+* Ω} {θ : K →+* Ω}

structure Visible (W : N.Selection) (f : ∀ v, Config (Local I B v) → ℂ)
    (U : ∀ x : W.Point, (Op (SpaceAt x))ˣ) (u : R →+* ℂ) (ρ : R →+* Ω) (θ : K →+* Ω) where
  channels : ∀ x y : W.Point, Matrix (SpaceAt x) (SpaceAt y) K →
    Matrix (SpaceAt y) (SpaceAt x) K → Prop
  edges : ∀ x y, W.link f x y ↔ ∃ M Z, channels x y M Z
  covers : ∀ x y, W.hit f x → ∀ M Z, channels x y M Z →
    ∃ (L : Matrix (SpaceAt x) (SpaceAt y) ℂ) (T : Matrix (SpaceAt y) (SpaceAt x) ℂ)
      (M' : Matrix (SpaceAt x) (SpaceAt y) R) (Z' : Matrix (SpaceAt y) (SpaceAt x) R)
      (a c : ℂ), W.Passage f x y L ∧ L * T = 1 ∧ a * c = 1 ∧
        M'.map u = a • ((U x).val * L * (U y).valᵀ) ∧
        Z'.map u = c • ((U y).invᵀ * T * (U x).inv) ∧ M'.map ρ = M.map θ ∧ Z'.map ρ = Z.map θ

variable {U}
def Visible.graph (v : W.Visible f U u ρ θ) :
    Relay.Graph W.Point K (fun x => SpaceAt x) :=
  ⟨W.starts f,W.link f,v.channels,v.edges⟩

include H ha avail in
theorem Visible.descent (v : W.Visible f U u ρ θ) (hu : Function.Injective u)
    (start : ∀ x, W.starts f x → ∀ L, shifted F U x L → ∃ M, Source u ρ θ L M) :
    Descent v.graph u ρ θ (shifted F U) where
  inj := hu
  start := start
  lift := by
    intro x y hx M Z hm
    obtain ⟨L,T,M',Z',a,c,b,hT,e,hM,hZ,r,s⟩ := v.covers x y hx M Z hm
    refine ⟨M',Z',r,s,?_⟩
    rw [hM,hZ]
    exact b.changed F U ha H avail hx hT e

end Holant.Pauli.Sites.Selection

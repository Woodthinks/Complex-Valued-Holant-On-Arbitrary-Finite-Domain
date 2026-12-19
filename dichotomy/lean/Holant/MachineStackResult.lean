import Holant.MachinePushedGround

/-!
# Extracting sector and Pauli labels with the same machine

Each local table has fixed physical dimensions. Its internal matrix
units, numbers of labels, and spectator multiplicities can vary.
The first extraction runs on the ket. For Pauli registers it runs
on the stacked trace projector obtained from that ket.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart
open Matrix
variable {X A H B C : Type} [Fintype A] [Fintype H] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq H] [DecidableEq B]
  {K L Ω : X → Type} [∀ x, Field (K x)] [∀ x, Field (L x)] [∀ x, Field (Ω x)]
  [∀ x, Fintype (K x)] [∀ x, Fintype (L x)] [∀ x, Algebra (K x) (L x)]
  [∀ x, Algebra (K x) (Ω x)] {enc : X → Word} {e : Index K} {f : Index L}
  {J : X → Type} [∀ x, Fintype (J x)] {Y : ∀ x, J x → Type}
  [∀ x i, Fintype (Y x i)] [∀ x i, DecidableEq (Y x i)] [∀ x i, Nonempty (Y x i)]
  {m : ∀ x, J x → ℕ} {d n : ℕ}

theorem Pieces.labels (g : Extension.Indexed enc e f) (θ : ∀ x, L x →ₐ[K x] Ω x)
    {F : ∀ x, Matrix (A × B) C (K x)} {P : ∀ x, Matrix A A (K x)}
    (hf : MatRead enc e F) (hp : MatRead enc e P)
    {D : ∀ x i, Y x i → Y x i → Matrix A A (Ω x)}
    (h : ∀ x, Pieces (D x) (m x)) (bounded : ∀ x i, m x i ≤ d)
    (sep : ∀ x, Multiplicity.Distinct (Ω x) d)
    (size : ∀ x, Fintype.card (J x) ≤ n) (degree : ∀ x, n.factorial ∣ Module.finrank (K x) (L x))
    (model : ∀ x N, N ∈ Space (entries (D x)) ↔
      Supported ((F x).map (algebraMap (K x) (Ω x))) ((P x).map (algebraMap (K x) (Ω x))) N) :
    ∃ R : ∀ x, Fin n → Matrix A A (L x), (∀ i, MatRead enc f (fun x => R x i)) ∧
      ∀ x, Cut.Padded (R x) ∧ ∃ r : Cut.Used (R x) ≃ J x,
        ∀ i, (θ x).toRingHom.mapMatrix (R x i.val) = block (D x) (r i) := by
  obtain ⟨Q,_,hq,_,eq⟩ := ground g.ground hf hp h bounded sep model
  exact Cut.many g θ size degree hq (Q := fun x => block (D x))
    (fun x => (h x).resolved) eq

theorem Stack.lines (g : Extension.Indexed enc e f) (θ : ∀ x, L x →ₐ[K x] Ω x)
    {F : ∀ x, Matrix ((A × H) × B) C (K x)} (hF : MatRead enc e F)
    {Q : ∀ x, Matrix ((A × H) × (A × H)) ((A × H) × (A × H)) (Ω x)}
    (hQ : ∀ x, Projection (Pushed ((F x).map (algebraMap (K x) (Ω x)))) (Q x))
    {D : ∀ x i, Y x i → Y x i → Matrix (A × A) (A × A) (Ω x)}
    (h : ∀ x, Pieces (D x) (m x)) (bounded : ∀ x i, m x i ≤ d)
    (sep : ∀ x, Multiplicity.Distinct (Ω x) d)
    (size : ∀ x, Fintype.card (J x) ≤ n) (degree : ∀ x, n.factorial ∣ Module.finrank (K x) (L x))
    (model : ∀ x N, N ∈ Space (Pieces.entries (D x)) ↔ Pushed (stack (Q x)) N) :
    ∃ R : ∀ x, Fin n → Matrix (A × A) (A × A) (L x),
      (∀ i, MatRead enc f (fun x => R x i)) ∧
      ∀ x, Cut.Padded (R x) ∧ ∃ r : Cut.Used (R x) ≃ J x,
        ∀ i, (θ x).toRingHom.mapMatrix (R x i.val) = Pieces.block (D x) (r i) := by
  obtain ⟨W,hw,z⟩ := compute g.ground hF hQ
  exact Pieces.labels g θ hw (MatRead.one g.ground _) h bounded sep size degree
    (fun x N => by rw [z,Matrix.map_one _ (map_zero _) (map_one _),Supported.full,model])

end Holant.Oracle.Chart

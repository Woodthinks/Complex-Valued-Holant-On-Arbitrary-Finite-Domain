import Holant.MachineFibreRelayValid

/-! The solver's line labels can be the actual accepted matrices. This makes
their enumeration immaterial and gives their copy tensor by finite search. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Source
open Matrix Oracle Oracle.Chart Oracle.Propagation
open scoped Classical

variable {K : Type} [Field K] [Fintype K]

/-- Use the numerical matrices themselves as distinct label names. -/
def useRelay (S : Source K) (picked : ∀ e, Relay.Label (S.D e) K → Prop) : Source K where
  v := S.v
  n := S.n
  r := S.r
  p := S.p
  D := S.D
  I := fun e => {M : Relay.Label (S.D e) K // picked e M}
  tags := fun _ => Subtype.fintype _
  Q := fun _ M => M.val
  f := S.f
  g := S.g
  scale := S.scale

theorem useRelay_range (S : Source K) (picked : ∀ e, Relay.Label (S.D e) K → Prop)
    (e : Fin S.n) (M : Relay.Label (S.D e) K) :
    M ∈ Set.range ((S.useRelay picked).Q e) ↔ picked e M :=
  ⟨fun ⟨j,h⟩ => h ▸ j.property,fun h => ⟨⟨M,h⟩,rfl⟩⟩

variable {Ω D I : Type} [Field Ω] [Algebra K Ω] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype I] [AddCommGroup I]

/-- Validate the selected numerical matrices using a complex packet and an
exact description of the accepted packed matrices. -/
theorem useRelay_packet (S : Source K) (picked : ∀ e, Relay.Label (S.D e) K → Prop)
    (e : Fin S.n) (T : Pauli.Projective D I) {U V : Channel.Op D} (uv : U * V = 1) (vu : V * U = 1)
    {O : ValuationSubring ℂ} (ρ : O →+* Ω) (units : ∀ z, ρ z ≠ 0 → IsUnit z)
    (hp : (Fintype.card D : Ω) ≠ 0) {Q : I → Relay.Label D K}
    (lift : ∀ j, Relay.Source O.subtype ρ (algebraMap K Ω) (T.changed U V j) (Q j))
    (orient : Bool) (a : S.D e ≃ D) {d : ℕ} (width : Fintype.card (S.D e) ≤ d)
    (padded : ∀ M, picked e M ↔ pack width M ∈ Set.range
      (pack width ∘ Weyl.reframe a (if orient then Weyl.opposite Q else Q))) :
    EdgeCertificate (S.useRelay picked) Ω e := by
  apply EdgeCertificate.of_residue_packet (S := S.useRelay picked) T uv vu ρ units hp lift orient a
    Subtype.val_injective
  ext M
  refine (S.useRelay_range picked e M).trans ((padded M).trans ?_)
  constructor
  · rintro ⟨j,h⟩
    exact ⟨j,(pack width).injective h⟩
  · rintro ⟨j,rfl⟩
    exact Set.mem_range_self j

variable {X : Type} {enc : X → Word} {K : X → Type} [∀ x, Field (K x)] [∀ x, Fintype (K x)]
  {r : Index K} {S : ∀ x, Source (K x)} {d : ℕ}
  {V : Wire S → Type} [∀ a, Fintype (V a)] {i : Index V}
  {seed : ∀ a, V a → Prop} {step : ∀ a, V a → V a → Prop}
  {initial : ∀ a : Wire S, V a × Relay.Label (Fin d) (K a.1) → Prop}
  {edge : ∀ a : Wire S, V a × Relay.Label (Fin d) (K a.1) →
    V a × Relay.Label (Fin d) (K a.1) → Prop}
  {good : ∀ a : Wire S, V a → Relay.Label (Fin d) (K a.1) → Prop}

def accepted (width : ∀ a : Wire S, Fintype.card ((S a.1).D a.2) ≤ d)
    (atWire : ∀ a, V a) (x : X) (e : Fin (S x).n) (M : Relay.Label ((S x).D e) (K x)) :=
  let a : Wire S := ⟨x,e⟩
  closure (seed a) (step a) (atWire a) ∧ good a (atWire a) (pack (width a) M)

/-- Compute the copy tensor of the same labels used by `useRelay`. Any
reached candidate lies inside the active coordinate width. -/
theorem observed_useRelay
    (search : Search ((wireIndex S).inspect enc) i (r.pull Sigma.fst) initial edge)
    (lift : ∀ a, Lift (seed a) (step a) (initial a) (edge a) (good a))
    {atWire : ∀ a, V a} (point : i.Item false (fun _ => True) ((wireIndex S).inspect enc) atWire)
    (width : ∀ a : Wire S, Fintype.card ((S a.1).D a.2) ≤ d)
    (supported : ∀ a M, closure (seed a) (step a) (atWire a) → good a (atWire a) M →
      M ∈ Set.range (pack (k := K a.1) (width a))) :
    Observed enc r (fun x => (S x).useRelay (accepted (seed := seed) (step := step) (good := good) width atWire x)) := by
  let pick := accepted (seed := seed) (step := step) (good := good) width atWire
  let T := fun x => (S x).useRelay (pick x)
  let _ : ∀ a : Wire S, Fintype ((S a.1).D a.2) := fun a => (S a.1).df _
  let _ : ∀ a : Wire S, Fintype ((T a.1).D a.2) := fun a => (T a.1).df _
  let _ : ∀ a : Wire S, Fintype ((T a.1).I a.2) := fun a => (T a.1).tags _
  let P := fun a : Wire S => pack (width a) ∘ (T a.1).Q a.2
  have mat : MatRead ((wireIndex S).inspect enc) (r.pull Sigma.fst) (fun a => Cut.copy (P a)) := by
    apply search.copy lift point (fun a => (pack (width a)).injective.comp Subtype.val_injective)
    intro a M
    constructor
    · rintro ⟨h,j⟩
      obtain ⟨N,rfl⟩ := supported a M h j
      exact ⟨⟨N,h,j⟩,rfl⟩
    · rintro ⟨⟨N,h,j⟩,rfl⟩
      exact ⟨h,j⟩
  exact Propagation.copies (Q := fun a : Wire S => (T a.1).Q a.2) width mat

end Holant.Quadratic.Mixed.WeylNetwork.Source

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open Oracle.Chart
variable {K : Type} [Field K] [Fintype K]

def useRelay (B : Fibre K) (picked : ∀ e, Relay.Label (B.reg.D e) K → Prop) : Fibre K :=
  { B with reg := B.reg.useRelay picked }

theorem useRelay_value (B : Fibre K) (picked : ∀ e, Relay.Label (B.reg.D e) K → Prop) :
    (B.useRelay picked).value = B.value := rfl

end Holant.Quadratic.Mixed.WeylNetwork.Fibre

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Change Oracle.Chart Relay
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {W : N.Selection} {f : ∀ v, Config (Local I B v) → ℂ}
  {F : W.Registering} {U : ∀ x : W.Point, (Op (SpaceAt x))ˣ}
  {K Ω : Type} [Field K] [Field Ω] [Fintype K] [Algebra K Ω]
  {O : ValuationSubring ℂ} {ρ : O →+* Ω}
  {v : W.Visible f U O.subtype ρ (algebraMap K Ω)}
  {x : W.Point} {hx : W.witnessed x} (M : Recovered F U ρ (algebraMap K Ω) x hx)
  (d : Descent v.graph O.subtype ρ (algebraMap K Ω) (shifted F U))
  {E : Type} (encode : ∀ i : W.Point, Label (SpaceAt i) K ↪ E)
  {T : Quadratic.Mixed.WeylNetwork.Source K} {e : Fin T.n}
  (order : T.D e ≃ SpaceAt x) (rev : Bool) {n : ℕ} (width : Fintype.card (T.D e) ≤ n)

abbrev Recovered.viewedPacket := Weyl.reframe order (if rev then Weyl.opposite M.Q else M.Q)

omit [Fintype K] in
include d in
/-- The padded graph has no extra accepted matrices when its label encoder
agrees with the incidence order on every recovered projector. -/
theorem Recovered.packed_range (format : E → Label (Fin n) K)
    (render : ∀ j, format (encode x (M.Q j)) =
      Oracle.Propagation.pack width (M.viewedPacket order rev j)) (a : E) :
    good encode O.subtype ρ (algebraMap K Ω) (shifted F U) x a →
    format a ∈ Set.range (Oracle.Propagation.pack width ∘ M.viewedPacket order rev) := by
  intro ha
  obtain ⟨j,rfl⟩ := (M.range d encode a).mp ha
  exact ⟨j,(render j).symm⟩

include d in
/-- In the numerical packing used by the solver, the propagation semantics
is precisely membership in the oriented recovered packet. -/
theorem Recovered.packet_readout (encode : ∀ i : W.Point, Label (SpaceAt i) K ↪ Label (Fin n) K)
    (render : ∀ j, encode x (M.Q j) =
      Oracle.Propagation.pack width (M.viewedPacket order rev j))
    (reached : W.hit f x) (picked : ∀ e, Label (T.D e) K → Prop)
    (lookup : ∀ A, picked e A ↔ W.hit f x ∧
      good encode O.subtype ρ (algebraMap K Ω) (shifted F U) x (Oracle.Propagation.pack width A)) :
    Quadratic.Mixed.WeylNetwork.Source.EdgeCertificate (T.useRelay picked) Ω e := by
  let _ := (packet F x hx).group
  have range : ∀ a, good encode O.subtype ρ (algebraMap K Ω) (shifted F U) x a ↔
      a ∈ Set.range (Oracle.Propagation.pack width ∘ M.viewedPacket order rev) := by
    intro a
    rw [M.range d encode a]
    exact Iff.of_eq (congrArg (a ∈ ·) (congrArg Set.range (funext render)))
  apply Quadratic.Mixed.WeylNetwork.Source.EdgeCertificate.of_oriented_range (S := T.useRelay picked)
    rev order (packet F x hx).T.cardinality M.cut M.apply Subtype.val_injective
  ext A
  refine (T.useRelay_range picked e A).trans ((lookup A).trans ((and_iff_right reached).trans ?_))
  refine (range _).trans ⟨?_,?_⟩
  · rintro ⟨j,h⟩
    exact ⟨j,(Oracle.Propagation.pack width).injective h⟩
  · rintro ⟨j,rfl⟩
    exact Set.mem_range_self j

end Holant.Pauli.Sites.Selection

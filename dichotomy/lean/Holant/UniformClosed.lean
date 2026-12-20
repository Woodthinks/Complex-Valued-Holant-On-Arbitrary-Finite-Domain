import Holant.ResidueBookedMachine

/-! The terminal computation is uniform in the tables themselves.
The alphabet fixes only the vertex degrees and the incidence encoding.
The tables in a state can vary independently at every vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
namespace Holant.Oracle.Modular.UniformResidue
open Channel.Filtration Integral UniformNormalMenus Pauli Oracle.Chart
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Integral.Model F}
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}

def ClosedProgram (T : Integral.Model F)
    (normal : (G : Instance F) → (k : Type) → [Field k] →
      Physical.Input k D (ports G) → Prop)
    (needs : Data D → Prop) : Prop :=
  ∀ {X : Type} (enc : X → Word) (G : X → Instance F) (p : X → ℕ) (K : X → Type)
    [∀ x, Fact (p x).Prime] [∀ x, Field (K x)] [∀ x, Fintype (K x)]
    [∀ x, DecidableEq (K x)] [∀ x, CharP (K x) (p x)]
    (ρ : ∀ x, AdjoinRoot T.poly →+* K x) (e : Index K) (i : D)
    (z : ∀ x, (start T (ρ x) (e.slot x) i (G x)).State),
    let S := fun x => (start T (ρ x) (e.slot x) i (G x)).loadState (z x)
    Computes enc (fun x => Encoding.input (G x)) → Counts enc p →
    Data.InputData enc S →
    (∀ x, Packed.Closed (Physical.pack (Many.ends (G x)) (z x).2)) →
    (∀ x, (S x).live → Normalizes (normal (G x)) (z x).2 (p x)) →
    (∀ x, needs (S x)) → e.Val enc (fun x => (S x).value)

omit [Nonempty D] in
private theorem change_decision {k C : Type} [Field k] [Fintype C]
    {A B : DecidableEq C} {f : Packed.Tensor k C D}
    (h : @Packed.Closed k C D _ _ A _ _ f) : @Packed.Closed k C D _ _ B _ _ f := by
  cases Subsingleton.elim A B
  exact h

theorem live_nonproduct (arity : ∀ i : F.Label,F.degree i ≤ b)
    (run : RunsBookedTerminal (T := T) (b := b) (M := M) (N := N) (E := E)) :
    ClosedProgram T (BookedNormal (b := b) (M := M) (J := N) (E := E))
      (fun s => s.live ∧ ¬s.PortProduct) := by
  intro X enc G p K prime field count dec char ρ e i₀ z S input primeRead data settled good h
  have live : ∀ x,(S x).live := fun x => (h x).1
  have closed : ∀ x,Packed.Closed (Physical.pack (S x).pin (S x).table) :=
    fun x => change_decision (settled x)
  choose Ω fΩ clΩ cΩ algΩ model hb using fun x =>
    (good x (live x)).booked_evaluation_model (live x)
  let _ : ∀ x,Field (Ω x) := fΩ
  let _ : ∀ x,IsAlgClosed (Ω x) := clΩ
  let _ : ∀ x,CharP (Ω x) (p x) := cΩ
  let _ : ∀ x,Algebra (K x) (Ω x) := algΩ
  let book : ∀ x,NormalBook (model x).model := fun x => Classical.choice (hb x).1
  obtain ⟨scan⟩ := scan_from_input (T := T) (G := G) (ρ := ρ) (e := e) (i₀ := i₀)
    (z := z) model p input data arity live closed
  let d := Fintype.card D
  apply Extension.enlarge (K := K) (e := e) p data.ops d.factorial (Nat.factorial_pos d)
  intro J fld size equality alg cp l extension degree
  let θ (x : X) : J x →ₐ[K x] Ω x := IsAlgClosed.lift
  obtain ⟨heads⟩ := TerminalScan.read_heads model scan extension θ (fun x => by rw [degree])
  obtain ⟨frames⟩ := SectorFrames.recover
    (extension.field.read Sigma.fst (Data.wireIndex S).origin) heads.pRead heads.padded
  exact run (G := G) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) p model book
    (fun x => (hb x).2) scan heads frames data extension input primeRead live (fun x => (h x).2)

variable {normal : (G : Instance F) → (k : Type) → [Field k] →
    Physical.Input k D (ports G) → Prop}

omit [Nonempty D] in
theorem ClosedProgram.live (h : ClosedProgram T normal (fun s => s.live ∧ ¬s.PortProduct)) :
    ClosedProgram T normal (fun s => s.live) := by
  intro X enc G p K prime field count dec char ρ e i z S hi hp hd hc hn hl
  refine Index.Item.cases _ (hd.portProduct hl) ?_ ?_
  · let Y := {x // (S x).PortProduct}
    let d := hd.again (Subtype.val : Y → X) (.identity _)
    exact d.value_of_portProduct (fun y => hl y.val) Subtype.property
  · let r := (Subtype.val : {x // ¬(S x).PortProduct} → X)
    exact h (fun y => enc (r y)) (G ∘ r) (fun y => p (r y)) (fun y => K (r y))
      (fun y => ρ (r y)) (e.pull r) i (fun y => z (r y)) (hi.read r (.identity _))
      (hp.read r (.identity _)) (hd.again r (.identity _)) (fun y => hc (r y))
      (fun y => hn (r y)) (fun y => ⟨hl (r y),y.property⟩)

omit [Nonempty D] in
theorem ClosedProgram.all (h : ClosedProgram T normal (fun s => s.live)) :
    ClosedProgram T normal (fun _ => True) := by
  intro X enc G p K prime field count dec char ρ e i z S hi hp hd hc hn _
  refine Index.Item.cases _ hd.live ?_ ?_
  · let r := (Subtype.val : {x // (S x).live} → X)
    exact h (fun y => enc (r y)) (G ∘ r) (fun y => p (r y)) (fun y => K (r y))
      (fun y => ρ (r y)) (e.pull r) i (fun y => z (r y)) (hi.read r (.identity _))
      (hp.read r (.identity _)) (hd.again r (.identity _)) (fun y => hc (r y))
      (fun y => hn (r y)) Subtype.property
  · apply (hd.ops.zero.read Subtype.val (.identity _)).cong
    intro y
    have hy : Physical.pack (S y.val).pin (S y.val).table = 0 := not_not.mp y.property
    change 0 = (S y.val).value
    unfold Data.value
    rw [hy]
    simp [Packed.contract]

end Holant.Oracle.Modular.UniformResidue

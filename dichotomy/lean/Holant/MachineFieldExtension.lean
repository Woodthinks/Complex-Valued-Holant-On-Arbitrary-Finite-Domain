import Holant.MachineFieldSearch

/-!
# Uniform arithmetic in any fixed-degree extension

The new numbering is chosen by the machine. It implements ground-field
embeddings, full arithmetic in the extension and recovery of any base
element from its extension coordinates. No irreducible polynomial or
basis is provided to the machine as advice.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Extension

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {K L : X → Type}
variable [∀ x, Field (K x)] [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)]
variable {e : Index K} {f : Index L} {n : ℕ}

structure Indexed (enc : X → Word) {K L : X → Type}
    [∀ x, Field (K x)] [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)]
    (e : Index K) (f : Index L) : Prop where
  ground : e.RingOps false (fun _ => True) enc
  field : f.RingOps false (fun _ => True) enc
  embed : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (v : ∀ y, K (a y)),
    Computes code (fun y => enc (a y)) → (e.pull a).Item false (fun _ => True) code v →
    (f.pull a).Item false (fun _ => True) code
      (fun y => algebraMap (K (a y)) (L (a y)) (v y))

theorem Indexed.read (h : Indexed enc e f) (a : Y → X)
    (ha : Computes code (fun y => enc (a y))) :
    Indexed code (e.pull a) (f.pull a) where
  ground := h.ground.read a ha
  field := h.field.read a ha
  embed r v hr := h.embed (a ∘ r) v (ha.read r hr)

theorem Indexed.trans {M : X → Type} [∀ x,Field (M x)] [∀ x,Algebra (K x) (M x)]
    [∀ x,Algebra (L x) (M x)] [∀ x,IsScalarTower (K x) (L x) (M x)]
    {g : Index M} (h : Indexed enc e f) (k : Indexed enc f g) :
    Indexed enc e g where
  ground := h.ground
  field := k.field
  embed a v ha hv := by
    have first := h.embed a v ha hv
    have second := k.embed a _ ha first
    apply second.cong
    intro y
    exact (IsScalarTower.algebraMap_apply (K (a y)) (L (a y)) (M (a y)) (v y)).symm

theorem Indexed.down (h : Indexed enc e f) {v : ∀ x, K x}
    (hv : f.Item false (fun _ => True) enc (fun x => algebraMap (K x) (L x) (v x))) :
    e.Item false (fun _ => True) enc v := by
  apply e.determine h.ground.clock
  exact ((h.embed Sigma.fst Sigma.snd e.origin e.element).eq (hv.read _ e.origin)).iff
    (fun y => (algebraMap (K y.1) (L y.1)).injective.eq_iff)

variable {t : ∀ x, Table n (K x)} (a : ∀ x, Coordinates (t x) (L x))

def number (e : Index K) (a : ∀ x, Coordinates (t x) (L x)) : Index L :=
  (e.power n).rename (fun x => (a x).decode.symm)

theorem number_of {r : Y → X} {v : ∀ y, L (r y)} {u : ∀ y, Vec n (K (r y))}
    (hu : VectorItem code (e.pull r) u)
    (h : ∀ y, (a (r y)).decode (u y) = v y) :
    ((number e a).pull r).Item false (fun _ => True) code v := by
  have z := hu.cong (w := fun y => (a (r y)).decode.symm (v y))
    (fun y => ((a (r y)).decode.eq_symm_apply).mpr (h y))
  exact z

theorem build (g : e.RingOps false (fun _ => True) enc) (h : TableItem enc e t) :
    Indexed enc e (number e a) where
  ground := g
  field := {
    clock := Index.power_clock g.clock n
    zero := number_of a (r := id) (zero g n) (fun x => (a x).zero)
    one := number_of a (r := id) (unit g h) (fun x => (a x).one)
    plus := by
      intro Y code r x y hr hx hy
      have f := g.read r hr
      let u := fun j => (a (r j)).decode.symm (x j)
      let v := fun j => (a (r j)).decode.symm (y j)
      exact number_of a (r := r) (plus (u := u) (v := v) f hx hy)
        (fun j => by simp [Coordinates.plus,u,v])
    times := by
      intro Y code r x y hr hx hy
      have f := g.read r hr
      let u := fun j => (a (r j)).decode.symm (x j)
      let v := fun j => (a (r j)).decode.symm (y j)
      exact number_of a (r := r) (times (u := u) (v := v) f (h.lift r hr) hx hy)
        (fun j => by simp [Coordinates.times,u,v]) }
  embed := by
    intro Y code r v hr hv
    exact number_of a (r := r)
      (smul (g.read r hr) hv (unit g h |>.lift r hr)) (fun y => (a (r y)).base _)

theorem extend [∀ x, Finite (K x)] (p : X → ℕ) [∀ x, Fact (p x).Prime]
    [∀ x, CharP (K x) (p x)] (g : e.RingOps false (fun _ => True) enc)
    (n : ℕ) [NeZero n] (hn : ∀ x, Module.finrank (K x) (L x) = n) :
    ∃ f : Index L, Indexed enc e f := by
  let _ : ∀ x, Module.Finite (K x) (L x) :=
    fun x => Module.finite_of_finrank_pos ((hn x).symm ▸ NeZero.pos n)
  obtain ⟨t,ht,v⟩ := search g n (fun x => exists_valid (hn x))
  let a := fun x => (present (p x) (hn x) (v x)).some
  exact ⟨number e a,build a g ht⟩

end Holant.Oracle.Extension

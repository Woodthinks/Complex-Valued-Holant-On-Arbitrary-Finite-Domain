import Holant.MachineMenus
import Holant.MachineFirst
import Holant.MachineLocalMap

/-! Producing a sampled unary transition by width descent. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ}
variable {E : X → Type} {e : ∀ x, E x → Word} {n : X → ℕ}
variable {Q : ∀ x, Learning.Oracle (E x) (S x).D}
variable {i : ∀ x, (S x).I} {γ : ∀ x, (S x).D (i x) → (S x).D (i x)}
variable {p : ∀ x, Learning.Pair (S x).D}
variable {v : ∀ x, Fin (n x+1) → Row (S x).D}

theorem Tape.reletter {j : ∀ x, (S x).I} {w : ∀ x, (S x).D (i x)}
    (hw : Tape enc (fun x => (S x).letter (i x)) w) (e : ∀ x, i x = j x) :
    Tape enc (fun x => (S x).letter (j x)) (fun x => e x ▸ w x) := by
  apply hw.cast
  intro x
  exact (show ∀ y (h : i x = y), (S x).letter (i x) (w x) =
    (S x).letter y (h ▸ w x) from fun y h => by subst y; rfl) _ (e x)

theorem Schema.repair_hit (S : Schema) (i : S.I) (γ : S.D i → S.D i)
    (p : Learning.Pair S.D) (f : Table S.D) (t : Sigma S.D) (h : t.1 = i) :
    S.letter i (γ (h ▸ t.2)) = S.entries.letter t (Learning.repair p i γ f t) := by
  subst i
  unfold Learning.repair
  rw [Function.update_self]
  rfl

variable (g : Catalogued enc S d)
variable (hp : Tape enc (fun x => (S x).witness) p) (hi : Tape enc (fun x => (S x).name) i)
variable (hγ : Tape enc (fun x => (S x).localMap (i x)) γ)

include g hp hi hγ in
theorem Catalogued.prescription {x : ∀ u, Row (S u).D} (hx : Tape enc (fun u => (S u).row) x) :
    Tape enc (fun u => (S u).pins) (fun u => Learning.prescription (p u) (i u) (γ u) (x u)) :=
  g.onSet (g.insert hp.fixed hi) (g.update hx hi (Catalogued.letterApply hγ (g.cell hx hi)))

include g hp hi hγ in
theorem Catalogued.repair {f : ∀ x, Table (S x).D} (hf : Tape enc (fun x => (S x).table) f) :
    Tape enc (fun x => (S x).table) (fun x => Learning.repair (p x) (i x) (γ x) (f x)) := by
  apply g.entries.row
  intro Y code r t hr ht
  have b := g.read r hr
  have a := hi.read r hr
  apply Tape.cases _ (ht.base.eq a (fun _ => Schema.unique _))
  · let q := fun y : {y // (t y).1 = i (r y)} => y.val
    have k := Builds.identity (ε := false) (ok := fun _ => True) (fun y => code (q y))
    have u := (ht.arg.read q k).reletter (j := fun y => i (r (q y))) (fun y => y.property)
    apply (Catalogued.letterApply ((hγ.read _ hr).read _ k) u).cast
    exact fun y => Schema.repair_hit _ _ _ _ _ _ y.property
  · have w := b.entries.cell (v := fun y => f (r y)) (hf.read _ hr) ht
    have m := Tape.choose (b.member (hp.fixed.read r hr) ht.base) ht.arg w
    apply (m.build.pullback Subtype.val).congr
    intro y
    dsimp only
    unfold Learning.repair
    rw [Function.update_of_ne y.property]
    split <;> rfl

variable (h : Callable enc S e Q) (hn : Counts enc n)
variable (hv : Tape enc (fun x => Tape.sectionCode (S x).row (n := n x+1)) v)
variable {lower : Learning.Solver} (hl : Programmable lower)
include g hp hi h hn hv hl

include hγ in
theorem Callable.trial :
    Tape enc (fun x => Tape.err (e x) (Tape.opt (S x).table))
      (fun x => Learning.trial lower (S x).L (Q x) (v x) (p x) (i x) (γ x)) := by
  let V := fun x (j : Fin (n x+1)) =>
    Learning.slice (Q x) (Learning.prescription (p x) (i x) (γ x) (v x j))
  have a : Family enc S e V := by
    intro Y code r k hr hk
    have z := g.read r hr
    exact (h.read r hr).slice z
      (z.prescription (hp.read _ hr) (hi.read _ hr) (hγ.read _ hr)
        ((hv.read r hr).sectionGet (i := k) hk))
  unfold Learning.trial
  apply (Family.enumerate a g (hn.add (.const _ 1)) hv).bind
  intro Y code r M hr hM
  let O := fun y (j : Fin (n (r y)+1)) => Learning.cylinder (M y) (v (r y) j) (V (r y) j)
  have z := g.read r hr
  have b : Family code (fun y => (S (r y)).entries) (fun y => e (r y)) O := by
    intro Z src q j hq hj
    have k := hr.read q hq
    exact (a (r ∘ q) j k hj).cylinder (z.read _ hq) (hM.read _ hq)
      ((hv.read (r ∘ q) k).sectionGet (i := j) hj)
  have t := hl (e := fun y => e (r y)) O z.entries (hn.read _ hr) @b
  apply (t.ask id _ (.identity _) z.entries.emptyPins).bind
  intro Z src q w hq hw
  apply Tape.ok
  apply hw.mapOption
  intro W input u f hu hf
  have k := (hr.read q hq).read u hu
  exact (g.read (r ∘ q ∘ u) k).repair (hp.read _ k) (hi.read _ k) (hγ.read _ k) hf

theorem Callable.learn {a b : ∀ x, (S x).D (i x)}
    (ha : Tape enc (fun x => (S x).letter (i x)) a)
    (hb : Tape enc (fun x => (S x).letter (i x)) b) :
    Tape enc (fun x => Tape.err (e x) (Tape.opt (S x).table))
      (fun x => Learning.learn lower (S x).L (Q x) (v x) (p x) (i x) (a x) (b x)) := by
  unfold Learning.learn
  apply (g.choices hi ha hb).chooseFirst (S := fun x => (S x).entries)
  intro Y code r t hr ht
  exact (h.read r hr).trial (g.read r hr) (hp.read _ hr) (hi.read _ hr) ht
    (hn.read r hr) (hv.read r hr) hl

end Holant.Oracle

import Holant.ChannelFlagRegisteredLineMenu
import Holant.MachineWeylLocatedOpposite
import Holant.ClassicalRouteOppositeMarks

/-! The registered line tables at the ends of a physical edge are
transposes in the calibrated book frames. A single head Weyl table
therefore supplies the inverse-transpose coordinates at the tail. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section

namespace Holant.Pauli.Sites.Profile.Charts

open Matrix Holant.Channel Holant.Cook.Directed Oracle.Chart.Weyl
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {B : (Σ v,I v) → Type} [∀ p,Fintype (B p)] [∀ p,Nonempty (B p)]
  {N : Sites S I B} {p : Σ v,I v} {P : N.Profile p} {M : FiniteForm.Menu}

abbrev rowLines (K : P.Charts M) (a : P.Point) (h : P.Marked a.1 a.2) :=
  (K.F a.1 a.2 h).T.changed (K.U a.1 a.2 h).val (K.U a.1 a.2 h).valᴴ

theorem rowLines_flip {t : N.Sources} {P : N.Profile t.val} {Q : N.Profile (N.σ t.val)}
    (e : Q = P.reverse (t := t)) {K : P.Charts M} {L : Q.Charts M} (he : HEq L (K.reverse (t := t)))
    (a : P.Point) (h : P.Marked a.1 a.2) :
    HEq (L.rowLines (flip t e a) ((flip_mark t e a).mpr h)) (Oracle.Chart.Weyl.opposite (K.rowLines a h)) := by
  subst Q
  obtain rfl := eq_of_heq he
  let T := (K.F a.1 a.2 h).T
  let V := K.U a.1 a.2 h
  exact (T.changed_transposed V).heq

theorem rowLines_flip_back {t : N.Sources} {P : N.Profile t.val} {Q : N.Profile (N.σ t.val)}
    (e : Q = P.reverse (t := t)) {K : P.Charts M} {L : Q.Charts M} (he : HEq L (K.reverse (t := t)))
    (a : P.Point) (h : P.Marked a.1 a.2) :
    HEq (K.rowLines a h) (Oracle.Chart.Weyl.opposite (L.rowLines (flip t e a) ((flip_mark t e a).mpr h))) := by
  subst Q
  obtain rfl := eq_of_heq he
  let T := (K.F a.1 a.2 h).T
  let V := K.U a.1 a.2 h
  have eq := congrArg (fun A => Oracle.Chart.Weyl.opposite A) (T.changed_transposed V)
  have eq' : Oracle.Chart.Weyl.opposite (Oracle.Chart.Weyl.opposite (K.rowLines a h)) = K.rowLines a h := by
    funext i
    ext ⟨a,b⟩ ⟨c,d⟩
    rfl
  exact (eq.trans eq').symm.heq

end Holant.Pauli.Sites.Profile.Charts

namespace Holant.Many.Restart.EmpiricalScan.Placed

open Matrix Pauli Cook.Directed Channel Gauge Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Oracle.Chart.Weyl
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {M : FiniteForm.Menu} (P : s.Placed M)

theorem rowRegister_calibrated (x : s.Selection.Point) (hx : s.Selection.witnessed x) :
    P.rowRegister x hx = (P.charts x.1).rowLines x.2 hx := by
  unfold rowRegister Pauli.Sites.Profile.Charts.rowLines
  rw [P.marked x hx]

theorem rowRegister_forward (t : d.sites.Sources) (a : (s.Selection.item t.val).Point)
    (h : (s.Selection.item t.val).Marked a.1 a.2) :
    let x : s.Selection.Point := ⟨t.val,a⟩
    let y : s.Selection.Point := ⟨d.sites.σ t.val,Pauli.Sites.Profile.flip t (s.Selection.dual t) a⟩
    let hy : s.Selection.witnessed y := (Pauli.Sites.Profile.flip_mark t (s.Selection.dual t) a).mpr h
    HEq (P.rowRegister y hy) (Oracle.Chart.Weyl.opposite (P.rowRegister x h)) := by
  intro x y hy
  have hx : s.Selection.witnessed x := h
  have eY := P.rowRegister_calibrated y hy
  have eX := congrArg (fun A => Oracle.Chart.Weyl.opposite A) (P.rowRegister_calibrated x hx).symm
  have e := Pauli.Sites.Profile.Charts.rowLines_flip (s.Selection.dual t) (P.coherent t) a h
  exact eY.heq.trans (e.trans eX.heq)

theorem rowRegister_backward (t : d.sites.Sources) (a : (s.Selection.item t.val).Point)
    (h : (s.Selection.item (d.sites.σ t.val)).Marked
      (Pauli.Sites.Profile.flip t (s.Selection.dual t) a).1 (Pauli.Sites.Profile.flip t (s.Selection.dual t) a).2) :
    let x : s.Selection.Point := ⟨t.val,a⟩
    let y : s.Selection.Point := ⟨d.sites.σ t.val,Pauli.Sites.Profile.flip t (s.Selection.dual t) a⟩
    let hx : s.Selection.witnessed x := (Pauli.Sites.Profile.flip_mark t (s.Selection.dual t) a).mp h
    HEq (P.rowRegister x hx) (Oracle.Chart.Weyl.opposite (P.rowRegister y h)) := by
  intro x y hx
  have hy : s.Selection.witnessed y := h
  have eX := P.rowRegister_calibrated x hx
  have eY := congrArg (fun A => Oracle.Chart.Weyl.opposite A) (P.rowRegister_calibrated y hy).symm
  have e := Pauli.Sites.Profile.Charts.rowLines_flip_back (s.Selection.dual t) (P.coherent t) a hx
  exact eX.heq.trans (e.trans eY.heq)

theorem rowRegister_along_wire {x y : s.Selection.Point} {U : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (g : s.Selection.Wire x y U) (h : s.Selection.witnessed x) :
    HEq (P.rowRegister y (g.witnessed.mp h)) (Oracle.Chart.Weyl.opposite (P.rowRegister x h)) := by
  cases g with
  | forward t a => exact P.rowRegister_forward t a h
  | backward t a => exact P.rowRegister_backward t a h

theorem register_count_reindex {x y : s.Selection.Point} (e : SpaceAt x ≃ SpaceAt y)
    (hx : s.Selection.witnessed x) (hy : s.Selection.witnessed y) : (P.packet x hx).n = (P.packet y hy).n := by
  rw [(P.packet x hx).size,(P.packet y hy).size,Fintype.card_congr e]

end Holant.Many.Restart.EmpiricalScan.Placed

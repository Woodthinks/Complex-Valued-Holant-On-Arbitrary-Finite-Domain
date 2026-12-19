import Holant.MachineScanDescend
import Holant.MachineMatSeek

/-! Bounded matrix searches for active projections and the full
support scan. The branch index can include zero and repeated
branches, so one padded finite table suffices at a local site. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Images
open Matrix
variable {X A B C J : Type} {K L : X → Type} [∀ x, Field (K x)] [∀ x, Field (L x)]
    [∀ x, Algebra (K x) (L x)] [Fintype A] [Fintype B]
    {enc : X → Word} {e : Index K} (k : e.RingOps false (fun _ => True) enc)
    {F : ∀ x, Matrix A B (K x)} {G : ∀ x, Matrix A C (K x)}
    {V : ∀ x, Matrix A A (L x)}
    {M : ∀ x, J → Matrix A B (K x)} {P : ∀ x, Matrix A A (K x)}
    {Q : ∀ x, J → Matrix A A (L x)}

include k

theorem active_align [Fintype C] (s : MatRead enc e F) (t : MatRead enc e G)
    (r : ∀ x, ∃ N, Align (F x) (G x) N) :
    ∃ U, MatRead enc e U ∧ ∀ x, Align (F x) (G x) (U x) := by
  have j : ∀ (Y : Type) (code : Y → Word) (a : Y → X) (u : ∀ y, Matrix A A (K (a y))),
      Computes code (fun y => enc (a y)) → MatRead code (e.pull a) u →
      Tests code (fun y => Align (F (a y)) (G (a y)) (u y)) := by
    intro Y code a u ha hu
    have d := k.read a ha
    have p := t.read a ha
    refine Known.and ?_ ((MatRead.mul d hu.tr p).eq p)
    apply MatRead.some d (fun y (v : Matrix B A (K (a y))) => F (a y) * v = u y)
    intro Z src b v hb hv
    exact (MatRead.mul (d.read b hb) (s.read (a ∘ b) (ha.read _ hb)) hv).eq (hu.read _ hb)
  exact MatRead.choose k (fun x => Align (F x) (G x)) (fun a => j _ _ a) r

theorem active [Fintype C] (s : MatRead enc e F) (t : MatRead enc e G)
    (h : ∀ x, Range ((F x).map (algebraMap (K x) (L x))) (V x))
    (g : ∀ x, Range ((G x).map (algebraMap (K x) (L x))) (V x)ᵀ) :
    ∃ U, MatRead enc e U ∧ ∀ x, (U x).map (algebraMap (K x) (L x)) = V x := by
  obtain ⟨U,u,hu⟩ := active_align k s t (fun x => align_exists (h x) (g x))
  exact ⟨U,u,fun x => align_unique (h x) (g x) (hu x).up⟩

theorem separator (s : ∀ i, MatRead enc e (fun x => M x i)) (i j : J) :
    Tests enc (fun x => Separates (M x) i j) := by
  apply MatRead.some k (fun x (T : Matrix A A (K x)) => T * M x i = M x i ∧ T * M x j = 0)
  intro Y code a T ha ht
  have d := k.read a ha
  have r := (s i).read a ha
  exact ((MatRead.mul d ht r).eq r).and
    ((MatRead.mul d ht ((s j).read a ha)).eq (MatRead.zero d _ _))

theorem branches [Fintype J] (s : ∀ i, MatRead enc e (fun x => M x i)) (t : MatRead enc e P)
    (h : ∀ x, Scan (fun i => (M x i).map (algebraMap (K x) (L x)))
      ((P x).map (algebraMap (K x) (L x))) (Q x)) :
    ∃ U : ∀ x, J → Matrix A A (K x), (∀ i, MatRead enc e (fun x => U x i)) ∧
      ∀ x i, (U x i).map (algebraMap (K x) (L x)) = Q x i := by
  have aux (i : J) : ∃ U, MatRead enc e U ∧ ∀ x, Rule (M x) (P x) i (U x) := by
    apply MatRead.choose k (fun x => Rule (M x) (P x) i) _ (fun x => (h x).exists i)
    intro Y code a T ha ht
    have d := k.read a ha
    have r := (s i).read a ha
    refine ((MatRead.mul d ht (t.read a ha)).eq ht).and
      (((MatRead.mul d ht r).eq r).and (Known.all fun j => ?_))
    exact ((separator k s i j).read a ha).imp
      ((MatRead.mul d ht ((s j).read a ha)).eq (MatRead.zero d _ _))
  choose U hu r using aux
  exact ⟨fun x i => U i x,hu,fun x i => (h x).unique i (r i x).up⟩

end Holant.Oracle.Chart.Images

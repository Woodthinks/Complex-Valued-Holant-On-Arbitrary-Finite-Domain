import Holant.MatchedCovers
import Holant.MachineNormalMenus

/-! The nonzero test suffices at both points of the modular descent.
A live reduction excludes the null orbit at its original base. The same
fact supplies the representative used by the algorithm, without adding a
test or a complex matrix to its input. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Oracle.Modular
open Integral Channel.Filtration Descent Many.Restart
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}
    {T : Integral.Model F} {G : Instance F} {k : Type} [Field k] [Finite k]
    {ρ : AdjoinRoot T.poly →+* k} {t : Physical.Input k D (ports G)}

theorem Reduced.from_live_menus (H : Many.LiveWhole F) (h : Reduced T ρ G t)
    (hn : Physical.pack (Many.ends G) t ≠ 0)
    (hv : 0 < G.vertices) {p : ℕ} [CharP k p] (hp : p.Prime) {S : Set ℂ} (hs : S.Finite)
    (hl : (prolong_avoiding hs).choose < p)
    (normal : ∀ L : Type, [Field L] → Physical.Input L D (ports G) → Prop)
    (hc : ∀ {L : Type} [Field L] [IsAlgClosed L] [CharP L p]
      (v : Place L), v.Rational p → v.Avoids S →
      ∀ (X : Physical.Input v.A D (ports G)) (d : Data v (Many.ends G) X),
      Nonempty (Menu p (normal L) d)) :
    Normalizes normal t p := by
  have : Nonempty (Fin G.vertices) := ⟨⟨0,hv⟩⟩
  let hi : Algebra.IsIntegral ℤ (AdjoinRoot (minpoly ℤ T.α)) :=
    AdjoinRoot.isIntegral_of_monic (minpoly.monic T.integral)
  obtain ⟨L,l,m,c,j,v,b,hι,hφ,hv,ha⟩ :=
    @Exists.choose_spec _ _ (prolong_avoiding hs) _ _ _ hi _ (specialize T.α) (specialize_inj T) ρ p _ hp hl
  let X : Physical.Input v.A D (ports G) := fun u r => b (T.table (G.graph.label u) r)
  have eb : bundle v (Many.ends G) X = b ∘ integral T G := by
    funext x
    simp only [bundle,X,Function.comp_apply,integral,map_prod]
  have he : v.A.subtype ∘ bundle v (Many.ends G) X =
      Packed.ofOperator (scale T G • Many.network G) := by
    rw [eb,← integral_complex]
    exact funext fun x => RingHom.congr_fun hι (integral T G x)
  have er : v.reduce ∘ bundle v (Many.ends G) X = Packed.lift j (packed T ρ G) := by
    rw [eb,← integral_map T G ρ]
    exact funext fun x => RingHom.congr_fun hφ (integral T G x)
  have hX : Fibre v (bundle v (Many.ends G) X) (Packed.lift j (Physical.pack (Many.ends G) t)) := by
    refine ⟨h.closed.residue j,?_,?_⟩
    · intro e
      exact hn (funext fun i => j.injective ((congrFun e i).trans (map_zero j).symm))
    rw [er]
    exact Packed.below_lift _ h.below
  have hx : Many.Local.tensor (Many.ends G) (complexify v X) = scale T G • Many.network G := by
    rw [bundle_generic,← Packed.ofOperator_tensor] at he
    ext x y
    exact congrFun he (Many.separate (x,y))
  obtain ⟨R⟩ := Many.representative_exists G
  have hf : Many.Restart.Family v (Many.ends G) X := by
    refine ⟨scale T G • R.val,?_,_,H G R (h.nonzero hn R),(Has.generator R.val).scalar _⟩
    rw [hx]
    exact scaled_limit T G R
  refine ⟨L,l,m,c,j,descend (normal := normal L) hp ?_ X hf hX⟩
  intro Y hy f
  obtain ⟨d⟩ := hy.data f
  obtain ⟨a⟩ := hc v hv ha Y d
  exact a.chart hp

open Book
variable {good : Instance F → ℕ → Prop}

set_option maxHeartbeats 600000 in
omit [Nonempty D] in
theorem OnLive.closed_of_liveWhole (h : OnLive T good) (w : Many.LiveWhole F) : OnClosed T good := by
  intro X enc H p K prime fld ft de char φ e i z hi hp hd hn hg hr
  let S := fun x => (start T (φ x) (e.slot x) i (H x)).loadState (z x)
  let Y := {x // (S x).live}
  let r := fun y : Y => y.val
  let R := fun y : Y => Classical.choice (Many.representative_exists (H (r y)))
  refine Oracle.Index.Item.cases _ hd.live ?_ ?_
  · exact h (fun y => enc (r y)) (H ∘ r) (fun y => p (r y)) (fun y => K (r y)) (fun y => φ (r y))
      (e.pull r) i (fun y => z (r y)) (hi.read r (.identity _)) (hp.read r (.identity _))
      (hd.again r (.identity _)) (fun y => hn (r y)) (fun y => hg (r y))
      (fun y => hr (r y)) (fun y => y.property) R
      (fun y => (hr (r y)).nonzero y.property (R y)) (fun y => w _ (R y) ((hr (r y)).nonzero y.property (R y)))
  · apply (hd.ops.zero.read Subtype.val (.identity _)).cong
    intro y
    have hy : Physical.pack (Many.ends (H y.val)) (z y.val).2 = 0 :=
      not_not.mp y.property
    have zero : Packed.contract (0 : Packed.Tensor (K y.val) (Many.Color (H y.val)) D) = 0 :=
      by simp [Packed.contract]
    exact ((congrArg Packed.contract hy).trans zero).symm

namespace UniformNormalMenus

variable {normal : (G : Instance F) → (k : Type) → [Field k] →
    Physical.Input k D (ports G) → Prop} (M : UniformNormalMenus F normal)

include M in
theorem sparse_live (T : Integral.Model F) (H : Many.LiveWhole F) : Sparse (NormalizesLive T normal) := by
  obtain ⟨E, hE, N, hN, hcond⟩ :=
    exists_bounded_menu_prime_conditions D M.arityBound M.periodBound M.palette M.extra_finite
  apply Sparse.of_prime_threshold (N := N)
  intro G hG p hp hNp k _ _ _ ρ t ht hLive
  apply ht.from_live_menus H hLive hG hp hE (hN.trans_lt hNp) (normal G)
  intro L _ _ _ v hv hAvoid X d
  exact M.menu G hG hp v hv (hcond L v hNp hAvoid)
    (fun i => by simpa only [Fintype.card_fin] using M.arity (G.graph.label i)) X d

include M in
theorem easy_live {T : Integral.Model F} (solver : LP.Solver) (H : Many.LiveWhole F)
    (evaluate : OnLiveWhen T (NormalizesLive T normal) (fun d => ¬d.PortProduct)) : Easy F :=
  OnClosed.easy solver (OnLive.closed_of_liveWhole evaluate.onLive_of_nonProduct H) (M.sparse_live T H)

end UniformNormalMenus

end Holant.Oracle.Modular

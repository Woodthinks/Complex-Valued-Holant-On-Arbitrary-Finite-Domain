import Holant.UniformPlace
import Holant.MachineNormalMenus

/-! Lifting a varying table at one place. A rational extension of the
place preserves all algebraic entries and their residues simultaneously.
The bound on the characteristic is chosen before the graph and the lift. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace Holant.Oracle.Modular.UniformResidue
open Channel.Filtration Descent Many.Restart
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}
  {K : Type} [Field K] {p : ℕ} {G : Instance F}

/-- A null orbit or a physical limit of the lifted sheet operator. -/
def PassesLift (G : Instance F) (y : Physical.Input ℂ D (ports G)) : Prop :=
  ∃ U ∈ closure (Many.orbit (Many.Local.tensor (Many.ends G) y)),
    U ≠ 0 → Pauli.Physical (Many.start U)

/-- Only a promise about the table. No place, complex entry or
choice of a passing limit appears in the input word. -/
def Admissible (G : Instance F) (p : ℕ) (t : Physical.Input K D (ports G)) : Prop :=
  ∃ (J : Type) (_ : Field J) (_ : CharP J p) (ι : K →+* J)
    (u : Place J) (y : Physical.Input u.algebraicPart D (ports G)),
    (∀ w a, u.algebraicReduce (y w a) = ι (t w a)) ∧
    PassesLift G (fun w a => u.algebraicIncl (y w a))

theorem admissible_of_lift {t : Physical.Input K D (ports G)}
    {J : Type} [Field J] [CharP J p] (ι : K →+* J) (u : Place J)
    (y : Physical.Input u.A D (ports G))
    (ha : ∀ w a, IsAlgebraic ℚ (y w a : ℂ))
    (hr : ∀ w a, u.reduce (y w a) = ι (t w a))
    (hm : PassesLift G (complexify u y)) :
    Admissible G p t :=
  ⟨J,inferInstance,‹CharP J p›,ι,u,fun w a => ⟨y w a,(u.mem_algebraicPart _).mpr (ha w a)⟩,hr,hm⟩

variable [Nonempty D] {normal : (G : Instance F) → (k : Type) → [Field k] →
    Physical.Input k D (ports G) → Prop}

def Sufficient (normal : (G : Instance F) → (k : Type) → [Field k] →
    Physical.Input k D (ports G) → Prop) (N : ℕ) : Prop :=
  ∀ (G : Instance F), 0 < G.vertices → ∀ {p : ℕ}, p.Prime → N < p →
    ∀ {K : Type} [Field K] [Finite K] [CharP K p] (t z : Physical.Input K D (ports G)),
    Admissible G p t →
    Packed.Below (Physical.pack (Many.ends G) t) (Physical.pack (Many.ends G) z) →
    Packed.Closed (Physical.pack (Many.ends G) z) →
    Physical.pack (Many.ends G) z ≠ 0 → Normalizes (normal G) z p

theorem threshold (M : UniformNormalMenus F normal) : ∃ N, Sufficient normal N := by
  obtain ⟨E,hE,N,_,conditions⟩ :=
    exists_bounded_menu_prime_conditions D M.arityBound M.periodBound M.palette M.extra_finite
  obtain ⟨m,extend⟩ := prolong_place_avoiding hE
  refine ⟨max N m,?_⟩
  intro G hG p hp hNp K field fin char t z ht below closed live
  have : Nonempty (Fin G.vertices) := ⟨⟨0,hG⟩⟩
  obtain ⟨J,fieldJ,charJ,ι,u,y,hy,U,lim,hU⟩ := ht
  obtain ⟨L,fieldL,algL,charL,j,v,b,inc,red,hv,ha⟩ := extend u hp (max_lt_iff.mp hNp).2
  let X : Physical.Input v.A D (ports G) := fun w a => b (y w a)
  have er : v.reduce ∘ bundle v (Many.ends G) X =
      Packed.lift (j.comp ι) (Physical.pack (Many.ends G) t) := by
    funext i
    simp only [Function.comp_apply,bundle,X,map_prod,Packed.lift,Physical.pack]
    refine Finset.prod_congr rfl fun w _ => ?_
    exact (RingHom.congr_fun red (y w _)).trans (congrArg j (hy w _))
  have hX : Fibre v (bundle v (Many.ends G) X)
      (Packed.lift (j.comp ι) (Physical.pack (Many.ends G) z)) := by
    refine ⟨closed.residue (j.comp ι),?_,?_⟩
    · intro e
      exact live (funext fun i => (j.comp ι).injective
        ((congrFun e i).trans (map_zero (j.comp ι)).symm))
    rw [er]
    exact Packed.below_lift _ below
  have hc : complexify v X = fun w a => u.algebraicIncl (y w a) :=
    funext fun w => funext fun a => RingHom.congr_fun inc (y w a)
  rw [← hc] at lim
  have fam : Many.Restart.Family v (Many.ends G) X :=
    ⟨U,lim,_,hU (live_limit hX lim),Has.generator U⟩
  refine ⟨L,fieldL,algL,charL,j.comp ι,descend (normal := normal G L) hp ?_ X fam hX⟩
  intro Y hY f
  obtain ⟨d⟩ := hY.data f
  obtain ⟨chart⟩ := M.menu G hG hp v hv
    (conditions L v (max_lt_iff.mp hNp).1 ha)
    (fun i => by simpa only [Fintype.card_fin] using M.arity (G.graph.label i)) Y d
  exact chart.chart hp

end Holant.Oracle.Modular.UniformResidue

import Holant.Dilation
import Mathlib.Topology.Sequences

/-! Uniqueness of a balanced limit up to the two edge unitaries.

The relation used here is the closure of the graph of the action. Neither the
approaching tensors nor their gauges have to be fixed. A coordinate that
vanishes at the limit is handled by restricting to the other coordinates,
then applying the same argument to the inverse dilations. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Gauge

open _root_.Holant.Directed Filter Topology
variable {D : Type} {z w : Four D}

open Classical in
def mask (z w : Four D) : Four D := fun x => if z x = 0 then 0 else w x

theorem mask_limit {s : ℕ → Four D} {r : ℕ → Weights D}
    (hs : Tendsto s atTop (𝓝 z)) (ht : Tendsto (fun n => dilate (r n) (s n)) atTop (𝓝 w)) :
    Tendsto (fun n => dilate (r n) z) atTop (𝓝 (mask z w)) := by
  refine tendsto_pi_nhds.mpr fun x => ?_
  by_cases h : z x = 0
  · simp only [mask, h, ite_true, dilate, mul_zero]
    exact tendsto_const_nhds
  · have hz := tendsto_pi_nhds.mp hs x
    have hw := tendsto_pi_nhds.mp ht x
    have hh := (hw.div hz h).mul (tendsto_const_nhds (x := z x))
    rw [div_mul_cancel₀ (w x) h] at hh
    simp only [mask, ite_eq_right h]
    refine hh.congr' ?_
    filter_upwards [hz.eventually_ne h] with n hn
    simp only [dilate, Pi.div_apply, mul_div_cancel_right₀ _ hn]

variable [Fintype D]

theorem mask_energy (z w : Four D) : energy (mask z w) ≤ energy w := by
  refine Finset.sum_le_sum fun x _ => ?_
  unfold mask
  split
  · rw [map_zero]
    exact Complex.normSq_nonneg _
  · exact le_rfl

theorem limit_displacement (hb : Balanced z) {s : ℕ → Four D} {r : ℕ → Weights D}
    (hs : Tendsto s atTop (𝓝 z)) (ht : Tendsto (fun n => dilate (r n) (s n)) atTop (𝓝 w)) :
    energy (mask z w - z) + energy z ≤ energy w := by
  have hm := mask_limit hs ht
  have he := energy_continuous.tendsto (mask z w)
  have hf := energy_continuous.tendsto (mask z w - z)
  refine le_trans ?_ (mask_energy z w)
  exact le_of_tendsto_of_tendsto' ((hf.comp (hm.sub tendsto_const_nhds)).add
    tendsto_const_nhds) (he.comp hm) (fun n => displacement z hb (r n))

theorem balanced_limits_equal (hz : Balanced z) (hw : Balanced w)
    {s : ℕ → Four D} {r : ℕ → Weights D}
    (hs : Tendsto s atTop (𝓝 z)) (ht : Tendsto (fun n => dilate (r n) (s n)) atTop (𝓝 w)) :
    z = w := by
  have h := limit_displacement hz hs ht
  have hj := limit_displacement hw (r := fun n => -r n) ht (by simpa only [dilate_neg])
  have m := energy_nonneg (mask z w - z)
  have k := energy_nonneg (mask w z - w)
  have e := sub_eq_zero.mp ((energy_eq_zero_iff (mask z w - z)).mp (by linarith))
  have f := sub_eq_zero.mp ((energy_eq_zero_iff (mask w z - w)).mp (by linarith))
  funext x
  by_cases t : z x = 0
  · simpa [mask,t] using congrFun f x
  · simpa [mask,t] using (congrFun e x).symm

variable [DecidableEq D]

def related (D : Type) [Fintype D] [DecidableEq D] : Set (Four D × Four D) :=
  {p | ∃ g, act g p.1 = p.2}

theorem independent_actions {X Y : Four D} (h : (X,Y) ∈ closure (related D))
    (a b : Bool → Gauge D) : (act a X, act b Y) ∈ closure (related D) := by
  let f : Four D × Four D → Four D × Four D := fun p => (act a p.1,act b p.2)
  have hc : Continuous f :=
    ((act_continuous a).comp continuous_fst).prodMk ((act_continuous b).comp continuous_snd)
  suffices closure (related D) ⊆ f ⁻¹' closure (related D) from this h
  refine closure_minimal ?_ (isClosed_closure.preimage hc)
  rintro ⟨x,y⟩ ⟨g,hg⟩
  change act g x = y at hg
  subst y
  apply subset_closure
  refine ⟨fun i => compose (b i) (compose (g i) (a i).reverse), ?_⟩
  change act _ (act a x) = act b (act g x)
  rw [← act_compose, ← act_compose, undo]

theorem limits_related {X U Y V : Four D} (h : (X,Y) ∈ closure (related D))
    (hu : U ∈ closure (orbit X)) (hv : V ∈ closure (orbit Y)) :
    (U,V) ∈ closure (related D) := by
  have h₁ (a : Bool → Gauge D) : (act a X,V) ∈ closure (related D) := by
    have hsub : closure (orbit Y) ⊆ (fun t => (act a X,t)) ⁻¹' closure (related D) := by
      refine closure_minimal ?_ (isClosed_closure.preimage (continuous_const.prodMk continuous_id))
      rintro _ ⟨b,rfl⟩
      exact independent_actions h a b
    exact hsub hv
  have hsub : closure (orbit X) ⊆ (fun t => (t,V)) ⁻¹' closure (related D) := by
    refine closure_minimal ?_ (isClosed_closure.preimage (continuous_id.prodMk continuous_const))
    rintro _ ⟨a,rfl⟩
    exact h₁ a
  exact hsub hu

theorem orbit_related {T U V : Four D} (hu : U ∈ closure (orbit T))
    (hv : V ∈ closure (orbit T)) : (U,V) ∈ closure (related D) :=
  limits_related (subset_closure ⟨_, act_identity T⟩) hu hv

theorem rotate_limit {g : ℕ → Bool → Rot D} {a : Bool → Rot D} {s : ℕ → Four D}
    (hg : Tendsto g atTop (𝓝 a)) (hs : Tendsto s atTop (𝓝 z)) :
    Tendsto (fun n => rotate (g n) (s n)) atTop (𝓝 (rotate a z)) :=
  by
    have h := (rotate_continuous.tendsto (a,z)).comp (hg.prodMk_nhds hs)
    simpa only [Function.comp_def] using h

set_option maxHeartbeats 450000 in
theorem limit_rotation (hz : Balanced z) (hw : Balanced w) (h : (z,w) ∈ closure (related D)) :
    ∃ u, rotate u z = w := by
  obtain ⟨p,hp,ht⟩ := mem_closure_iff_seq_limit.mp h
  have hlink (n : ℕ) : ∃ (u v : Bool → Rot D) (r : Weights D),
      dilate r (rotate u (p n).1) = rotate v (p n).2 := by
    obtain ⟨g,hg⟩ := hp n
    obtain ⟨a,b,t,he⟩ := decompose g
    exact ⟨b,fun i => (a i)⁻¹,t,by rw [← hg,he,rotate_inv]⟩
  choose u v r hr using hlink
  let : FirstCountableTopology (Rot D) :=
    (show IsInducing (Y := D → D → ℂ) (fun a : Rot D => fun i j => a.val i j) from ⟨rfl⟩).firstCountableTopology
  let : CompactSpace (Rot D) := compact_rot
  obtain ⟨⟨a,b⟩,φ,hφ,hc⟩ := CompactSpace.tendsto_subseq (fun n => (u n,v n))
  have hq := ht.comp hφ.tendsto_atTop
  have ha : Tendsto (fun n => rotate (u (φ n)) (p (φ n)).1) atTop (𝓝 (rotate a z)) :=
    rotate_limit ((continuous_fst.tendsto _).comp hc) ((continuous_fst.tendsto _).comp hq)
  have hb : Tendsto (fun n => rotate (v (φ n)) (p (φ n)).2) atTop (𝓝 (rotate b w)) :=
    rotate_limit ((continuous_snd.tendsto _).comp hc) ((continuous_snd.tendsto _).comp hq)
  have he := balanced_limits_equal (rotate_balanced hz a) (rotate_balanced hw b)
    (r := r ∘ φ) ha (by simpa only [Function.comp_apply,hr] using hb)
  exact ⟨fun i => (b i)⁻¹ * a i,by rw [← rotate_mul (fun i => (b i)⁻¹) a z,he,rotate_inv]⟩

theorem balanced_unique {T U V : Four D} (hu : U ∈ closure (orbit T))
    (hv : V ∈ closure (orbit T)) (bu : Balanced U) (bv : Balanced V) :
    ∃ u, rotate u U = V :=
  limit_rotation bu bv (orbit_related hu hv)

end Holant.Gauge

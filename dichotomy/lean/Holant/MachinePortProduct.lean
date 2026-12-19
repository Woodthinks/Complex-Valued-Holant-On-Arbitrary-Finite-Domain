import Holant.ListedLive
import Holant.ListFirst
import Holant.ListRing

/-! Polynomial-time contraction of local tables that factor over their ports.
The factors are recovered from one nonzero row per vertex. The procedure then
contracts each edge independently, including the two ends of a loop. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book
open scoped Classical

variable {D : Type} [Fintype D] {X : Type} {enc : X → Word}
    {S : X → Data D}

def anchor (d : Data D) (h : d.live) (v : d.W) : d.I v → D :=
  (d.localTable v).firstOf (fun t => d.table v t ≠ 0) ((d.live_iff.mp h) v)

theorem anchor_ne (d : Data D) (h : d.live) (v : d.W) : d.table v (d.anchor h v) ≠ 0 :=
  (d.localTable v).first_valid (fun t => d.table v t ≠ 0) ((d.live_iff.mp h) v)

def portWeight (d : Data D) (h : d.live) (v : d.W) (i : d.I v) (u : D) : d.K :=
  d.table v (Function.update (d.anchor h v) i u) / d.table v (d.anchor h v)

def PortProduct (d : Data D) : Prop :=
  ∀ v, ∃ (c : d.K) (g : d.I v → D → d.K),
    ∀ t, d.table v t = c * ∏ i, g i (t i)

theorem portProduct_iff (d : Data D) (h : d.live) : d.PortProduct ↔
    ∀ v t, d.table v t = d.table v (d.anchor h v) * ∏ i, d.portWeight h v i (t i) := by
  constructor
  · intro hs v t
    obtain ⟨c, g, hg⟩ := hs v
    let a := d.anchor h v
    have ha : d.table v a ≠ 0 := d.anchor_ne h v
    have hn : c ≠ 0 ∧ ∀ i, g i (a i) ≠ 0 := by
      rw [hg, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at ha
      exact ⟨ha.1, fun i => ha.2 i (Finset.mem_univ i)⟩
    have one (i : d.I v) (u : D) : d.portWeight h v i u = g i u / g i (a i) := by
      change d.table v (Function.update a i u) / d.table v a = _
      rw [div_eq_div_iff ha (hn.2 i)]
      simp only [hg, mul_assoc]
      have he : (∏ j ∈ Finset.univ.erase i, g j (Function.update a i u j)) =
          ∏ j ∈ Finset.univ.erase i, g j (a j) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [← Finset.mul_prod_erase _ (fun j => g j (Function.update a i u j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun j => g j (a j)) (Finset.mem_univ i), Function.update_self, he]
      ac_rfl
    simp only [one, hg, Finset.prod_div_distrib, mul_assoc]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.mpr (fun i _ => hn.2 i))]
  · intro hs v
    exact ⟨d.table v (d.anchor h v), d.portWeight h v, hs v⟩

def endWeight (d : Data D) (h : d.live) (e : d.C) (b : Bool) (u : D) : d.K :=
  d.portWeight h (d.pin.symm (e,b)).1 (d.pin.symm (e,b)).2 u

def edgeValue (d : Data D) (h : d.live) (e : d.C) : d.K :=
  ∑ u : D, d.endWeight h e false u * d.endWeight h e true u

theorem value_of_portProduct (d : Data D) (h : d.live) (hs : d.PortProduct) :
    d.value = (∏ v, d.table v (d.anchor h v)) * ∏ e, d.edgeValue h e := by
  classical
  have factors := (d.portProduct_iff h).mp hs
  unfold value Packed.contract Physical.pack
  calc
    _ = ∑ x : d.C → D, ∏ v, d.table v (d.anchor h v) *
        ∏ i, d.portWeight h v i (Physical.layout d.pin D (Packed.diagonal x) v i) := by
      exact Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun v _ => factors v _
    _ = _ := by
      simp only [Finset.prod_mul_distrib, ← Finset.mul_sum]
      congr 1
      unfold edgeValue
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      calc
        _ = ∏ p : Σ v, d.I v, d.portWeight h p.1 p.2
            (Physical.layout d.pin D (Packed.diagonal x) p.1 p.2) :=
          (Fintype.prod_sigma _).symm
        _ = ∏ p : d.C × Bool, d.endWeight h p.1 p.2 (x p.1) := by
          apply Fintype.prod_equiv d.pin
          intro p
          unfold endWeight
          rw [Prod.eta, Equiv.symm_apply_apply]
          rfl
        _ = _ := by simp only [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]

variable {v : ∀ x, (S x).W} {i : ∀ x, (S x).I (v x)} {u : X → D} {e : ∀ x, (S x).C}

private theorem InputData.anchor (h : InputData enc S) (hl : ∀ x, (S x).live)
    (hv : Read enc (fun x => (S x).nodes) v) :
    Read enc (fun x => (S x).localTable (v x)) (fun x => (S x).anchor (hl x) (v x)) := by
  apply Book.select (h.labels_list hv) (fun x => ((S x).live_iff.mp (hl x)) (v x))
  intro Y code r t hr ht
  exact ((h.entries r (fun y => v (r y)) t hr (hv.read r hr) ht).eq
    (h.ops.zero.read r hr)).not

theorem update_read (h : InputData enc S) (hv : Read enc (fun x => (S x).nodes) v)
    (hi : Read enc (fun x => (S x).pos (v x)) i)
    (hu : Read enc (fun _ => Book.fixed D) u)
    {t : ∀ x, (S x).I (v x) → D} (ht : Read enc (fun x => (S x).localTable (v x)) t) :
    Read enc (fun x => (S x).localTable (v x)) (fun x => Function.update (t x) (i x) (u x)) := by
  have hpos := h.pos id v (.identity _) hv
  apply Book.tabulate hpos
  intro Y code r j hr hj
  have eq := Book.eq hj (hi.read r hr)
  have hjt := Book.lookup (b := fun _ _ => Book.fixed D) (v := fun y => t (r y))
    (i := j) (hpos.read r hr) (ht.read r hr) hj
  exact (Tape.choose eq (hu.read r hr) hjt).cong
    (fun y => by simp [Function.update_apply])

private theorem InputData.portWeight (h : InputData enc S) (hl : ∀ x, (S x).live)
    (hv : Read enc (fun x => (S x).nodes) v) (hi : Read enc (fun x => (S x).pos (v x)) i)
    (hu : Read enc (fun _ => Book.fixed D) u) :
    (order S).Val enc (fun x => (S x).portWeight (hl x) (v x) (i x) (u x)) := by
  have a := h.anchor hl hv
  exact h.ops.div (h.entries id v _ (.identity _) hv (update_read h hv hi hu a))
    (h.entries id v _ (.identity _) hv a)

/-- The incidence can be read from its wire and its orientation by a search
over the list of vertex ports. This also applies to the two ends of a loop. -/
theorem InputData.readEnd (h : InputData enc S) (he : Read enc (fun x => (S x).wires) e)
    {b : X → Bool} (hb : Tests enc b) :
    Read enc (fun x => Book.sigma (S x).nodes (S x).pos) (fun x => (S x).pin.symm (e x,b x)) := by
  apply Book.determine (Book.list_sigma h.nodes h.pos)
  intro Y code r p hr hp
  obtain ⟨hc, hd⟩ := h.pin r (fun y => (p y).1) (fun y => (p y).2) hr (Book.first hp) (Book.second hp)
  apply ((Book.eq hc (he.read r hr)).and (hd.eq (hb.read r hr))).iff
  intro y
  change ((S (r y)).pin (p y)).1 = e (r y) ∧ ((S (r y)).pin (p y)).2 = b (r y) ↔ _
  rw [Equiv.eq_symm_apply]
  exact ⟨fun ⟨a,c⟩ => Prod.ext a c, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

theorem InputData.portProduct (h : InputData enc S) (hl : ∀ x, (S x).live) :
    Tests enc (fun x => (S x).PortProduct) := by
  apply (Book.all h.nodes (f := fun x v => ∀ t, (S x).table v t =
    (S x).table v ((S x).anchor (hl x) v) * ∏ i, (S x).portWeight (hl x) v i (t i)) ?_).iff
    (fun x => ((S x).portProduct_iff (hl x)).symm)
  intro Y code r v hr hv
  have d := h.again r hr
  apply Book.all (d.labels_list hv)
  intro Z src q t hq ht
  have c := d.again q hq
  have vw := hv.read q hq
  have p := c.pos id _ (.identity _) vw
  have prod := c.ops.timesAll (f := fun z j => (S (r (q z))).portWeight (hl _) (v (q z)) j (t z j)) p (by
    intro U source s j hs hj
    exact (c.again s hs).portWeight (fun z => hl (r (q (s z)))) (vw.read s hs) hj
      (Book.lookup (p.read s hs) (ht.read s hs) hj))
  exact (c.entries id _ _ (.identity _) vw ht).eq
    (c.ops.mul (c.entries id _ _ (.identity _) vw (c.anchor (fun z => hl (r (q z))) vw)) prod)

theorem InputData.value_of_portProduct (h : InputData enc S) (hl : ∀ x, (S x).live)
    (hs : ∀ x, (S x).PortProduct) : (order S).Val enc (fun x => (S x).value) := by
  have a := h.ops.timesAll (f := fun x v => (S x).table v ((S x).anchor (hl x) v)) h.nodes (by
    intro Y code r v hr hv
    have d := h.again r hr
    exact h.entries r v _ hr hv (d.anchor (fun y => hl (r y)) hv))
  have b := h.ops.timesAll (f := fun x e => (S x).edgeValue (hl x) e) h.wires (by
    intro Y code r e hr he
    have d := h.again r hr
    apply d.ops.total (a := fun _ => Book.fixed D)
      (f := fun y u => (S (r y)).endWeight (hl (r y)) (e y) false u *
        (S (r y)).endWeight (hl (r y)) (e y) true u) (list_fixed D _)
    intro Z src q u hq hu
    have c := d.again q hq
    have get (b : Bool) : (order (fun z => S (r (q z)))).Val src
        (fun z => (S (r (q z))).endWeight (hl (r (q z))) (e (q z)) b (u z)) := by
      have endRead := c.readEnd (he.read q hq) (Known.const src b)
      exact c.portWeight (fun z => hl (r (q z))) (Book.first endRead) (Book.second endRead) hu
    exact c.ops.times id (.identity _) (get false) (get true))
  exact (h.ops.mul a b).cong (fun x => ((S x).value_of_portProduct (hl x) (hs x)).symm)

end Holant.Channel.Filtration.Data

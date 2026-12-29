import FivePair

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}

variable {u : D → Fifth} {s : D → Bool}


def keepPort (g : Port G u → Bool) (x : D) : Bool :=
  if hx : repeated G u x then g ⟨x,hx⟩ else false

lemma keep_yes (g : Port G u → Bool) (x : Port G u) : keepPort g x.val = g x :=
  dite_eq_left x.property

lemma keep_only (g : Port G u → Bool) (x : D) (h : keepPort g x = true) : repeated G u x := by
  by_contra ne
  simp [keepPort,ne] at h

variable [Fintype D] {g : Port G u → Bool}

theorem port_recover (h : G.PlainCubic) (hu : Flow5 G u)
    (hg : PortChoice (oppositePort h.cubic) (fiveStep h.cubic) g) :
    Match5 G u (keepPort g) := by
  have duet : Duet G u (keepPort g) := by
    refine ⟨keep_only g,fun x hx => ?_⟩
    let p : Port G u := ⟨x,hx⟩
    change keepPort g (oppositePort h.cubic p).val = !(keepPort g p.val)
    rw [keep_yes,keep_yes,hg.pick]
  have across (x : D) (hx : keepPort g x = true) : keepPort g (G.edge x) = true := by
    let p : Port G u := ⟨x,duet.1 x hx⟩
    have hv : g p = true := (keep_yes _ p).symm.trans hx
    have hy : repeated G u (G.edge x) := by
      by_contra ne
      have he := hg.blocked p ((closed_port h hu p).mpr ne)
      rw [hv] at he
      contradiction
    let q : Port G u := ⟨_,hy⟩
    have hs : fiveStep h.cubic (oppositePort h.cubic p) q := by
      rw [fiveStep,port_turn _ hu]
    exact (keep_yes g q).trans ((hg.pass hs).trans (by rw [hg.pick,hv];rfl))
  refine ⟨fun x => ?_,exactly_one h.cubic hu duet,duet.1⟩
  by_cases hx : keepPort g x = true
  · exact (across x hx).trans hx.symm
  · have ne : keepPort g (G.edge x) ≠ true := by
      intro hh
      have e := across _ hh
      rw [G.plain_eq h.plain] at e
      exact hx e
    rw [Bool.eq_false_iff.mpr hx,Bool.eq_false_iff.mpr ne]

theorem port_from_match (h : G.PlainCubic) (hu : Flow5 G u) (hm : Match5 G u s) :
    PortChoice (oppositePort (u := u) h.cubic) (fiveStep h.cubic) (fun x => s x.val) := by
  have eq (x : Port G u) : s (oppositePort h.cubic x).val = !(s x.val) :=
    (partner_picked h.cubic hu hm).2 _ x.property
  refine ⟨eq,?_,?_⟩
  · intro x y t
    rw [fiveStep] at t
    rw [←t,hm.edge,eq]
  · intro x hx
    apply Bool.eq_false_iff.mpr
    intro he
    exact (closed_port h hu x).mp hx (hm.use _ ((hm.edge _).trans he))

def EvenFive (h : G.Cubic) (u : D → Fifth) : Prop :=
  EvenLanes (oppositePort (u := u) h) (fiveStep h)

/-- Every maximal open run has an even number of stations, exactly
    when some matching of the repeated values covers every station. -/
theorem matched_iff (h : G.PlainCubic) (hu : Flow5 G u) :
    (∃ s, Match5 G u s) ↔ EvenFive h.cubic u := by
  unfold EvenFive
  rw [← parity_ports (five_lanes h hu) (five_rhythm h.cubic hu)]
  exact ⟨fun ⟨_,hs⟩ => ⟨_,port_from_match h hu hs⟩,fun ⟨_,hg⟩ => ⟨_,port_recover h hu hg⟩⟩

theorem lanes_iff (hp : G.Planar) (h : G.PlainCubic) :
    G.FourColorable ↔ ∃ k, Five G k ∧ EvenFive h.cubic (diff5 G k) := by
  rw [five_iff hp h]
  constructor
  · rintro ⟨k,s,hk,hs⟩
    exact ⟨k,hk,(matched_iff h (flow_gradient h hk)).mp ⟨s,hs⟩⟩
  · rintro ⟨k,hk,he⟩
    obtain ⟨s,hs⟩ := (matched_iff h (flow_gradient h hk)).mpr he
    exact ⟨k,s,hk,hs⟩

end Xinghan.Plane

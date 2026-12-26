import TwinStar
import TraceSieve
import ThinSpectrum

/-!
# 由 q 邻点指定的频率

任取非空的一批自由分量，各分量均有一个点邻接 q。
所有连续五步受阻的起点在这些开关上逐位一致。
故对应的出口容斥系数绝对值恰好是持续受阻的起点数。
-/

namespace Xinghan.Twin

open Xinghan.Reduction (Graph Supports cut)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 lanePin laneSupport switchCube)
open Xinghan.SignCube (character indicator response walsh)
open Classical

variable {V I : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c d : V → Color}

theorem active_character (L : List I) {t σ τ : I → Bool}
    (same : ∀ i, t i = true → σ i = τ i) :
    character L t σ = character L t τ := by
  unfold character
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  by_cases h : t i = true
  · rw [same i h]
  · simp [SignCube.sigma,h]

/-- P 是阻挡事件。若在所选频率上 P 内所有点的符号相同，
    其补集的非零频率读数便等于该符号乘以阻挡数再取负。 -/
theorem locked_signal {L : List I} (nd : L.Nodup) {P : (I → Bool) → Prop}
    {t σ : I → Bool} (nz : ∃ i ∈ L, t i = true)
    (fixed : ∀ τ, P τ → ∀ i, t i = true → σ i = τ i) :
    walsh L (indicator (fun τ => ¬ P τ)) t =
      -(character L t σ * (Sieve.count (switchCube L) P : Int)) := by
  rw [SignCube.walsh_not L nd P t nz,← SignCube.walsh_count]
  apply congrArg Neg.neg
  unfold walsh SignCube.total
  rw [← SignCube.sum_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro τ _
  by_cases h : P τ
  · simp [indicator,h,SignCube.character_zero,active_character L (fixed τ h)]
  · simp [indicator,h]

def AtQ (G : Graph V) (v : V) (x : Seat → V) (l : List V) (c : V → Color)
    (i : Key (cut G v).edge (lanePin x l) c) := ∃ u, (cut G v).edge (x q) u ∧ i.val u

theorem q_code_fixed (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (hd : Good G v d) (ch : Chart (c ∘ x) p f)
    (pair : (f B).1 = (f C).1) (sd : Same (lanePin x l) c d) (two : Split G v x l c d)
    {σ τ : Key (cut G v).edge (lanePin x l) c → Bool}
    (jσ : Stuck5 G v x f (realize (cut G v).edge (lanePin x l) c σ))
    (jτ : Stuck5 G v x f (realize (cut G v).edge (lanePin x l) c τ))
    {i : Key (cut G v).edge (lanePin x l) c} (near : AtQ G v x l c i) :
    σ i = τ i := by
  obtain ⟨u,e,m⟩ := near
  have ok (ρ : Key (cut G v).edge (lanePin x l) c → Bool) :=
    (mem_block (laneSupport x l) hc).mpr (valid hc ρ)
  have eq := q_stuck_equal w hs hc hd ch pair sd two (ok σ) (ok τ) jσ jτ e
  simpa [realize,change,tag_of_mem i m,BitFiber.read] using congrArg Prod.snd eq


/-- 单一的起点编码就能同时决定每个指定非空方向上的符号。
    若没有五步受阻的起点，所有这些非零频率的读数均为零。 -/
theorem q_response (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (hd : Good G v d) (ch : Chart (c ∘ x) p f)
    (pair : (f B).1 = (f C).1) (sd : Same (lanePin x l) c d) (two : Split G v x l c d) :
    let L := ids (laneSupport x l) (cut G v).edge c
    let T := traceTests G v x l f c
    ∃ σ, ∀ t, (∃ i, t i = true) → (∀ i, t i = true → AtQ G v x l c i) →
      response L t T = -(character L t σ *
        (Sieve.count (RimCell G v x l c) (Stuck5 G v x f) : Int)) := by
  let J := Key (cut G v).edge (lanePin x l) c
  let P := fun τ : J → Bool => Stuck5 G v x f (realize (cut G v).edge (lanePin x l) c τ)
  have pick : ∃ σ : J → Bool, ∀ τ, P τ → ∀ i, AtQ G v x l c i → σ i = τ i := by
    by_cases h : ∃ σ, P σ
    · obtain ⟨σ,k⟩ := h
      exact ⟨σ,fun _ m _ a => q_code_fixed w hs hc hd ch pair sd two k m a⟩
    · exact ⟨fun _ => false,fun τ k => False.elim (h ⟨τ,k⟩)⟩
  obtain ⟨σ,fixed⟩ := pick
  refine ⟨σ,?_⟩
  intro t nz near
  obtain ⟨i,a⟩ := nz
  have pr : Clauses.Avoids (traceTests G v x l f c) = fun τ => ¬ P τ :=
    funext fun τ => propext (avoids_trace hs τ)
  have nd := ids_nd (laneSupport x l) (cut G v).edge c
  have all := ids_all (laneSupport x l) (cut G v).edge c
  rw [SignCube.response_eq nd all,pr,RimCell,block,count_map]
  exact locked_signal nd ⟨i,all i,a⟩ (fun τ h j b => fixed τ h j (near j b))

theorem q_response_size (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (hd : Good G v d) (ch : Chart (c ∘ x) p f)
    (pair : (f B).1 = (f C).1) (sd : Same (lanePin x l) c d) (two : Split G v x l c d)
    {t : Key (cut G v).edge (lanePin x l) c → Bool}
    (nz : ∃ i, t i = true) (near : ∀ i, t i = true → AtQ G v x l c i) :
    (response (ids (laneSupport x l) (cut G v).edge c) t (traceTests G v x l f c)).natAbs =
      Sieve.count (RimCell G v x l c) (Stuck5 G v x f) := by
  obtain ⟨σ,h⟩ := q_response w hs hc hd ch pair sd two
  rw [h t nz near]
  rcases SignCube.character_sign (ids (laneSupport x l) (cut G v).edge c) t σ with e|e <;>
    simp [e]

theorem q_response_nonzero (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (hd : Good G v d) (ch : Chart (c ∘ x) p f)
    (pair : (f B).1 = (f C).1) (sd : Same (lanePin x l) c d) (two : Split G v x l c d)
    {t : Key (cut G v).edge (lanePin x l) c → Bool}
    (nz : ∃ i, t i = true) (near : ∀ i, t i = true → AtQ G v x l c i)
    (someJam : ∃ y ∈ RimCell G v x l c, Stuck5 G v x f y) :
    response (ids (laneSupport x l) (cut G v).edge c) t (traceTests G v x l f c) ≠ 0 := by
  obtain ⟨y,my,jy⟩ := someJam
  have pos : 0 < Sieve.count (RimCell G v x l c) (Stuck5 G v x f) :=
    List.length_pos_of_mem (Clauses.mem_restrict.mpr ⟨my,jy⟩)
  rw [← q_response_size w hs hc hd ch pair sd two nz near] at pos
  intro no
  simp [no] at pos


/-- 任一有实际见证的阻挡事件都必须逐一钉住 q 邻域的所有自由位。
    钉住的取值对整张表相同。 -/
theorem q_event_forced (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (hd : Good G v d) (ch : Chart (c ∘ x) p f)
    (pair : (f B).1 = (f C).1) (sd : Same (lanePin x l) c d) (two : Split G v x l c d)
    {σ : Key (cut G v).edge (lanePin x l) c → Bool}
    (blocked : ¬ Clauses.Avoids (traceTests G v x l f c) σ)
    {E : Clauses.Event (Key (cut G v).edge (lanePin x l) c)}
    (m : E ∈ traceTests G v x l f c) (live : ∃ τ, Clauses.Fires E τ)
    {i : Key (cut G v).edge (lanePin x l) c} (near : AtQ G v x l c i)
    (a : Bool) : E i a ↔ a = σ i := by
  have jσ := byContradiction (fun h => blocked ((avoids_trace hs σ).mpr h))
  have force (τ) (fire : Clauses.Fires E τ) : τ i = σ i :=
    q_code_fixed w hs hc hd ch pair sd two
      (byContradiction fun h => (avoids_trace hs τ).mpr h E m fire) jσ near
  obtain ⟨τ,fire⟩ := live
  constructor
  · intro e
    have h := force (Clauses.setBit i a τ) ((Clauses.fires_set E i a τ).mpr
      ⟨e,fun j _ => fire j⟩)
    simpa [Clauses.setBit] using h
  · intro eq
    rw [eq,← force τ fire]
    exact fire i

/-- 选一张不可删减子表。全部 q 方向的绝对值公式在这张表上同时成立，
    并且表中每一项都以相同取值限制每个 q 自由位。 -/
theorem q_core (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (hd : Good G v d) (ch : Chart (c ∘ x) p f)
    (pair : (f B).1 = (f C).1) (sd : Same (lanePin x l) c d) (two : Split G v x l c d) :
    let T := traceTests G v x l f c
    let L := ids (laneSupport x l) (cut G v).edge c
    ∃ K, K.Sublist T ∧ K.Nodup ∧ Clauses.Irredundant K ∧
      (∀ σ, Clauses.Avoids K σ ↔ Clauses.Avoids T σ) ∧
      (∀ σ, ¬ Clauses.Avoids K σ → ∀ E ∈ K, ∀ i, AtQ G v x l c i →
        ∀ a, E i a ↔ a = σ i) ∧
      (∀ t, (∃ i, t i = true) → (∀ i, t i = true → AtQ G v x l c i) →
        (response L t K).natAbs = Sieve.count (RimCell G v x l c) (Stuck5 G v x f)) := by
  obtain ⟨K,sub,nd,ir,eq,all⟩ := SignCube.thin_spectrum
    (ids_nd (laneSupport x l) (cut G v).edge c) (ids_all (laneSupport x l) (cut G v).edge c)
    (traceTests G v x l f c)
  refine ⟨K,sub,nd,ir,eq,?_,?_⟩
  · intro σ no E m i near a
    obtain ⟨τ,fires,_⟩ := ir E m
    exact q_event_forced w hs hc hd ch pair sd two (mt (eq σ).mpr no) (sub.subset m)
      ⟨τ,fires⟩ near a
  · intro t nz near
    rw [all]
    exact q_response_size w hs hc hd ch pair sd two nz near

end Xinghan.Twin

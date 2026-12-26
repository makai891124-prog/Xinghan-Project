import SharedDisk

/-!
# 每个分量的对边表都有偶数项

以初态的 A、D 作为两端的标记，分别收集正向边和倒写的反向边。
取任一顶点的指示函数作势，便得到两张表各端点按重数相等。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (Edge Face)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {fs : List (Face V)}
  {σ : Bits G v x l c} {i : K G v x l c}

/-- 只翻转在初态中从 D 指向 A 的边，保留方向所在的列表。 -/
theorem Setup.orient_collar (P : Setup G v x l f c) (σ : Bits G v x l c)
    (es : List (Edge V)) (on : ∀ e ∈ es, P.collar i e.1 e.2) :
    ∃ pos neg : List (Edge V), es.Perm (pos ++ neg.map Prod.swap) ∧
      (∀ e ∈ pos, P.start σ e.1 = f A ∧ P.start σ e.2 = f D) ∧
      (∀ e ∈ neg, P.start σ e.1 = f A ∧ P.start σ e.2 = f D) := by
  induction es with
  | nil => exact ⟨[],[],.nil,by simp,by simp⟩
  | cons e es ih =>
    obtain ⟨pos,neg,order,hp,hn⟩ := ih (fun t m => on t (List.mem_cons_of_mem _ m))
    obtain ⟨a,b⟩ := e
    have edge := on (a,b) List.mem_cons_self
    have ne : P.start σ a ≠ P.start σ b :=
      (valid (pin := lanePin x l) P.proper σ).1 _ _ edge.2.2.1
    rcases P.ad_two edge.1 σ with ha|ha
    · have hb := (P.ad_two edge.2.1 σ).resolve_left (fun h => ne (ha.trans h.symm))
      refine ⟨(a,b)::pos,neg,order.cons _,?_,hn⟩
      intro t m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨ha,hb⟩
      · exact hp _ m
    · have hb := (P.ad_two edge.2.1 σ).resolve_right (fun h => ne (ha.trans h.symm))
      refine ⟨pos,(b,a)::neg,(order.cons _).trans List.perm_middle.symm,hp,?_⟩
      intro t m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨hb,ha⟩
      · exact hn _ m

theorem indicator_line (u : V) (es : List (Edge V)) :
    lineSum (fun b d => (if d = u then 1 else 0 : Int) - (if b = u then 1 else 0)) es =
      ((es.map Prod.snd).count u : Int) - ((es.map Prod.fst).count u : Int) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [line_cons,ih]
    by_cases ha : a = u <;> by_cases hb : b = u <;>
      simp [ha,hb] <;> omega

theorem Setup.collar_sides (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (i : K G v x l c) :
    ∃ pos neg : List (Edge V), (fs.flatMap (P.collarAt i)).Perm (pos ++ neg.map Prod.swap) ∧
      (pos.map Prod.fst).Perm (neg.map Prod.fst) ∧
      (pos.map Prod.snd).Perm (neg.map Prod.snd) ∧
      (∀ e ∈ pos, P.start σ e.1 = f A ∧ P.start σ e.2 = f D) ∧
      (∀ e ∈ neg, P.start σ e.1 = f A ∧ P.start σ e.2 = f D) := by
  obtain ⟨pos,neg,order,hp,hn⟩ := P.orient_collar (i := i) σ
    (fs.flatMap (P.collarAt i)) (fun _ m => P.mem_collar surface m)
  have both (u : V) :
      (pos.map Prod.fst).count u = (neg.map Prod.fst).count u ∧
      (pos.map Prod.snd).count u = (neg.map Prod.snd).count u := by
    let ψ := fun t => if t = u then (1 : Int) else 0
    have h := P.collar_gradient hs surface i ψ
    have eq : lineSum (fun b d => ψ d - ψ b) (pos ++ neg.map Prod.swap) = 0 :=
      (Ten.perm_sum (order.map (fun e : Edge V => ψ e.2 - ψ e.1))).symm.trans h
    unfold ψ at eq
    rw [indicator_line] at eq
    simp only [List.map_append,List.map_map,List.count_append,
      show Prod.snd ∘ (@Prod.swap V V) = Prod.fst from rfl,
      show Prod.fst ∘ (@Prod.swap V V) = Prod.snd from rfl] at eq
    have absent (es : List (Edge V)) (pick : Edge V → V) (j : Ink)
        (read : ∀ e ∈ es, P.start σ (pick e) = f j) (off : P.start σ u ≠ f j) :
        (es.map pick).count u = 0 := by
      apply List.count_eq_zero_of_not_mem
      intro m
      obtain ⟨e,g,rfl⟩ := List.mem_map.mp m
      exact off (read e g)
    by_cases ha : P.start σ u = f A
    · have hd : P.start σ u ≠ f D := fun h => nomatch P.chart.separate (ha.symm.trans h)
      have p := absent pos Prod.snd D (fun e m => (hp e m).2) hd
      have n := absent neg Prod.snd D (fun e m => (hn e m).2) hd
      omega
    · have p := absent pos Prod.fst A (fun e m => (hp e m).1) ha
      have n := absent neg Prod.fst A (fun e m => (hn e m).1) ha
      omega
  exact ⟨pos,neg,order,List.perm_iff_count.mpr (fun u => (both u).1),
    List.perm_iff_count.mpr (fun u => (both u).2),hp,hn⟩

theorem Setup.collar_margins (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (i : K G v x l c) :
    ∃ pos neg : List (Edge V), (fs.flatMap (P.collarAt i)).Perm (pos ++ neg.map Prod.swap) ∧
      (pos.map Prod.fst).Perm (neg.map Prod.fst) ∧
      (pos.map Prod.snd).Perm (neg.map Prod.snd) := by
  obtain ⟨pos,neg,order,a,d,_⟩ := P.collar_sides hs surface i
  exact ⟨pos,neg,order,a,d⟩

theorem Setup.collar_split (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (i : K G v x l c) :
    ∃ pos neg : List (Edge V), (fs.flatMap (P.collarAt i)).Perm (pos ++ neg.map Prod.swap) ∧
      pos.length = neg.length ∧
      (∀ e ∈ pos, P.start σ e.1 = f A ∧ P.start σ e.2 = f D) ∧
      (∀ e ∈ neg, P.start σ e.1 = f A ∧ P.start σ e.2 = f D) := by
  obtain ⟨pos,neg,order,a,_,hp,hn⟩ := P.collar_sides hs surface i
  exact ⟨pos,neg,order,by simpa using a.length_eq,hp,hn⟩

theorem Setup.collar_even (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (i : K G v x l c) :
    ∃ k : Nat, (fs.flatMap (P.collarAt i)).length = 2 * k := by
  obtain ⟨pos,neg,order,eq,_⟩ := P.collar_split hs surface i
  refine ⟨neg.length,?_⟩
  rw [order.length_eq,List.length_append,List.length_map,eq]
  omega

end Xinghan.Joint

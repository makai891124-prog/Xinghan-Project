import ElevenTight

/-!
# 八项表剩余两个未命中的顶点

由六级势逐层穿过，加上一级和三级各出现一次，读出两端的真实相邻点。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time Stamp Across)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)} {u z w y : V}

theorem Setup.gate_seven (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (op : P.opposed fs σ i)
    (gate : P.gateAt fs i u z) (mark : stamp (P.history σ u) 1) :
    Across (stamp (P.history σ z)) (stamp (P.history σ u)) ∨
    P.out σ i = σ i := by
  obtain ⟨e,k⟩ := P.opposed_gate hs surface op gate
  have off : ¬ stamp (P.history σ u) 0 := fun h => ((P.collar_clock hs e).sparse 0 h).1 mark
  have z0 := (Ten.zero_edge (P.collar_pair hs e) (P.collar_avoid hs e)
    (P.collar_avoid hs (P.collar_symm e))).resolve_left off
  have seven : stamp (P.history σ u) 7 := byContradiction fun no => k (iff_of_false off no)
  exact or_iff_not_imp_right.mpr (fun go => P.across_step hs go (P.collar_symm e) z0 seven)

theorem Setup.high_four (P : Setup G v x l f c) (σ : Bits G v x l c)
    (k : stamp (P.history σ u) 0) (g : P.heightSix σ i u = 4) :
    stamp (P.history σ u) 4 := by
  simp only [Setup.heightSix,sixLevel,k,ite_true] at g
  grind only

theorem Setup.high_two (P : Setup G v x l f c) (σ : Bits G v x l c)
    (k : stamp (P.history σ u) 0) (g : P.heightSix σ i u = 2) :
    stamp (P.history σ u) 3 := by
  simp only [Setup.heightSix,sixLevel,k,ite_true] at g
  grind only

theorem Setup.oct_seventeen (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8) :
    ∃ u a b, P.gateAt fs i u a ∧ P.gateAt fs i u b ∧ a ≠ b ∧
      (∀ t, stamp (P.history σ u) t ↔ t = 1 ∨ t = 7) ∧
      (∀ t, stamp (P.history σ a) t ↔ t = 0 ∨ t = 3 ∨ t = 6) ∧
      (∀ t, stamp (P.history σ b) t ↔ t = 0 ∨ t = 4) ∧
      ∀ y w, P.gateAt fs i y w → (stamp (P.history σ y) 1 ∧ ¬ stamp (P.history σ y) 4 ↔ y = u) := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have one := (P.two_missed hs ht surface links op nz small).2
  obtain ⟨u,b,ub,k,fb⟩ := P.six_neighbors hs ht surface op nz 3 (by decide) (by decide)
  obtain ⟨a,v,av,fa,h⟩ := P.six_neighbors hs ht surface op nz 2 (by decide) (by decide)
  have eq : v = u := P.level_unique hs surface one ub k _ _ av.symm h
  subst v
  have ⟨u1,u4⟩ := (P.missed_levels hs (P.opposed_gate hs surface op ub).1).2.1.mp k
  have left := (P.gate_seven hs surface op av.symm u1).resolve_right go
  have right := (P.gate_seven hs surface op ub u1).resolve_right go
  have a3 := P.high_two σ left.zero fa
  have b4 := P.high_four σ right.zero fb
  have a4 : ¬ stamp (P.history σ a) 4 := (left.left 3 a3).1
  have a5 : ¬ stamp (P.history σ a) 5 := (left.left 3 a3).2
  have a6 := Ten.last_window left.right left.pair left.seven u4 a4 a5
  have b3 : ¬ stamp (P.history σ b) 3 := fun p => (right.left 3 p).1 b4
  have b5 : ¬ stamp (P.history σ b) 5 := (right.left 4 b4).1
  have b6 : ¬ stamp (P.history σ b) 6 := (right.left 4 b4).2
  have u2 : ¬ stamp (P.history σ u) 2 := (left.right 1 u1).1
  have u3 : ¬ stamp (P.history σ u) 3 := (left.right 1 u1).2
  refine ⟨u,a,b,av.symm,ub,fun h => b3 (h ▸ a3),?_,?_,?_,?_⟩
  · intro t
    simpa [u1,u2,u3,u4,or_comm] using Ten.seven_shape left.right left.rv left.off0 left.seven t
  · intro t
    simpa [a3,a4,a5,a6] using Ten.zero_shape left.left left.lu left.zero left.off7 t
  · intro t
    simpa [b3,b4,b5,b6] using Ten.zero_shape right.left right.lu right.zero right.off7 t
  · intro y w gate
    rw [← (P.missed_levels hs (P.opposed_gate hs surface op gate).1).2.1]
    exact ⟨P.level_unique hs surface one ub k _ _ gate,fun e => e.symm ▸ k⟩


theorem Setup.gate_inbound (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (gate : P.gateAt fs i u z) :
    ∃ a, (a,u) ∈ fs.flatMap (P.collarAt i) := by
  rcases gate with m|m
  · apply byContradiction
    intro no
    let f (k : V) := unitOf (k = u)
    have bound (L : List (Ten.Edge V)) (sub : L ⊆ fs.flatMap (P.collarAt i)) :
        lineSum (fun a b => f b - f a) L ≤ 0 ∧
        ((u,z) ∈ L → lineSum (fun a b => f b - f a) L < 0) := by
      induction L with
      | nil => simp [lineSum]
      | cons e L ih =>
        have h := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
        have off : e.2 ≠ u := fun eq => no ⟨e.1,eq ▸ sub List.mem_cons_self⟩
        have zero : f e.2 = 0 := by simp [f,unitOf,off]
        have nn : 0 ≤ f e.1 := unit_nonneg _
        rw [line_cons,zero]
        refine ⟨by omega,fun g => ?_⟩
        rcases List.mem_cons.mp g with rfl|g
        · have one : f u = 1 := by simp [f,unitOf]
          change 0 - f u + _ < _
          omega
        have := h.2 g
        omega
    have h := (bound _ (fun _ m => m)).2 m
    rw [P.collar_gradient hs surface i f] at h
    omega
  · exact ⟨_,m⟩

theorem Setup.dual_level (P : Setup G v x l f c) (hs : P.live σ)
    (e : P.collar i a b) (hit : P.dualHit σ i a) :
    P.heightSix σ i a = 2 ∨ P.heightSix σ i a = 4 := by
  obtain ⟨a0,a1⟩ := (P.opening hs e).1.mp hit.1
  simp only [Setup.heightSix,sixLevel,a0,a1,hit]
  grind only

theorem Setup.next_zero (P : Setup G v x l f c) (hs : P.live σ)
    (e : P.collar i a b) (zero : P.heightSix σ i a = 0)
    (jump : P.jumpSix σ i a b + P.gateLoad σ i a b = 1) :
    P.heightSix σ i b = 1 := by
  have off : ¬ P.dualHit σ i a := fun h => by have := P.dual_level hs e h; omega
  have k := P.height_range σ i b
  change 6 * P.flow σ a b + P.heightSix σ i b - P.heightSix σ i a +
    (unitOf (P.dualHit σ i a) + unitOf (P.dualHit σ i b)) = 1 at jump
  by_cases h : P.dualHit σ i b
  · have := P.dual_level hs (P.collar_symm e) h
    simp [unitOf,off,h] at jump
    omega
  simp [unitOf,off,h] at jump
  omega

theorem Setup.oct_post (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8)
    (gate : P.gateAt fs i a b) (zero : P.heightSix σ i a = 0) :
    ∃ z, P.gateAt fs i a z ∧ P.heightSix σ i z = 1 := by
  obtain ⟨n,t,c,_⟩ := P.oct_single hs ht surface links op nz small
  have tight : 6 * (P.net fs σ i / 10).natAbs + 2 * P.dualCount fs σ i =
      ((fs.flatMap (P.collarAt i)).length : Int) := by omega
  rcases t with pos|neg
  · obtain ⟨z,m⟩ := P.flag_site (fun _ => True) hs surface gate trivial
    have h := (P.six_saturation hs ht surface op nz tight m).resolve_right (fun h => by omega)
    exact ⟨z,.inl m,P.next_zero hs (P.mem_collar surface m) zero h.2⟩
  · obtain ⟨z,m⟩ := P.gate_inbound hs surface gate
    have h := (P.six_saturation hs ht surface op nz tight m).resolve_left (fun h => by omega)
    refine ⟨z,.inr m,P.next_zero hs (P.collar_symm (P.mem_collar surface m)) zero ?_⟩
    unfold Setup.jumpSix Setup.flow Setup.gateLoad at h ⊢
    omega


theorem Setup.oct_147 (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8)
    (gate : P.gateAt fs i b d) (ev : P.moveEvent σ d b) :
    ∃ u a, P.gateAt fs i d u ∧ P.gateAt fs i u a ∧ d ≠ a ∧
      (∀ t, stamp (P.history σ b) t ↔ t = 3 ∨ t = 7) ∧
      (∀ t, stamp (P.history σ d) t ↔ t = 0 ∨ t = 6) ∧
      (∀ t, stamp (P.history σ u) t ↔ t = 1 ∨ t = 4 ∨ t = 7) ∧
      stamp (P.history σ a) 0 ∧ stamp (P.history σ a) 3 ∧
      ∀ y w, P.gateAt fs i y w → (stamp (P.history σ y) 1 ∧ stamp (P.history σ y) 4 ↔ y = u) := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have one := (P.two_missed hs ht surface links op nz small).1
  obtain ⟨d0,d6,d3,b3⟩ := ev
  obtain ⟨bd,ofb⟩ := P.opposed_gate hs surface op gate
  have db := P.collar_symm bd
  have b0 := (P.collar_pair hs db).1 0 d0
  have b7 : stamp (P.history σ b) 7 := byContradiction fun n => ofb (iff_of_false b0 n)
  have m := P.across_step hs go db d0 b7
  have d4 : ¬ stamp (P.history σ d) 4 := fun h => (m.left 4 h).2 d6
  have d5 : ¬ stamp (P.history σ d) 5 := fun h => (m.left 5 h).1 d6
  have zero : P.heightSix σ i d = 0 := by simp [Setup.heightSix,sixLevel,d0,d3,d4]
  obtain ⟨u,du,h⟩ := P.oct_post hs ht surface links op nz small gate.symm zero
  obtain ⟨v,a,va,k,fa⟩ := P.six_neighbors hs ht surface op nz 1 (by decide) (by decide)
  have eq : v = u := P.level_unique hs surface one du.symm h _ _ va k
  subst v
  obtain ⟨u1,u4⟩ := (P.missed_levels hs (P.opposed_gate hs surface op va).1).1.mp h
  have right := (P.gate_seven hs surface op va u1).resolve_right go
  have a3 := P.high_two σ right.zero fa
  have u2 : ¬ stamp (P.history σ u) 2 := (right.right 1 u1).1
  have u3 : ¬ stamp (P.history σ u) 3 := (right.right 1 u1).2
  refine ⟨u,a,du,va,fun e => d3 (e.symm ▸ a3),m.only_three b3,?_,?_,right.zero,a3,?_⟩
  · intro t
    simpa [d3,d4,d5,d6] using Ten.zero_shape m.left m.lu m.zero m.off7 t
  · intro t
    simpa [u1,u2,u3,u4,or_comm,or_left_comm,or_assoc] using
      Ten.seven_shape right.right right.rv right.off0 right.seven t
  · intro y w g
    rw [← (P.missed_levels hs (P.opposed_gate hs surface op g).1).1]
    exact ⟨P.level_unique hs surface one du.symm h _ _ g,fun e => e.symm ▸ h⟩

end Xinghan.Joint

import ElevenSignals

/-!
# 同一个第五时刻，两类第三点接到不同的根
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
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Ten (stamp Time Clock Avoid)
variable {u z w y g h : V}

open Xinghan.Shadow.Seat
open Xinghan.Kempe (Walk Two Link)

theorem Setup.middle_bd (P : Setup G v x l f c) (hs : P.live σ) :
    Link (cut G v).edge (P.half σ) (f B) (f D) (x q) (x t) := by
  have way : Link (cut G v).edge (P.half σ) (P.half σ (x q)) (P.half σ (x t))
      (x q) (x t) := (hs.2 0 (by decide)).2.1
  have ch := Twin.chart_of_same P.chart (P.half_valid hs).2
  rw [show P.half σ (x q) = f B from ch.read q,
    show P.half σ (x t) = f D from ch.read t] at way
  exact way

theorem Setup.middle_other (P : Setup G v x l f c) (hs : P.live σ)
    (mem : b ∈ l) (ac : Two (P.half σ) (f A) (f C) b)
    (miss : ¬ runHit G v x f (P.half σ) 0 b) :
    Link (cut G v).edge (P.half σ) (f A) (f C) (x s) b := by
  have ne : (f A).1 ≠ (f C).1 := by
    intro eq
    rcases Fixed.two_in_one_bit (f B) (f C) (f A) (fun h => nomatch P.chart.separate h)
      P.pair (eq.trans P.pair.symm) with h|h <;> exact nomatch P.chart.separate h
  obtain ⟨j,path⟩ := P.half_pinned hs _ _ ne b mem ac
  have ch := Twin.chart_of_same P.chart (P.half_valid hs).2
  have last := path.ends
  have read : P.half σ (x j) = f (Shadow.raw j) := by
    have k := ch.read j
    cases j <;> exact k
  have allowed := last.imp (fun h => ch.separate (read.symm.trans h))
      (fun h => ch.separate (read.symm.trans h))
  have back := Reduction.reverse_walk path
  cases j with
  | p => exact (miss back).elim
  | q => simp [Shadow.raw] at allowed
  | r =>
    have start : Link (cut G v).edge (P.half σ) (f A) (f C) (x s) (x r) :=
      (Walk.start (x := x s) (.inr (ch.read s))).step (.inr (P.wheel.edge r)) (.inl (ch.read r))
    exact start.append back
  | s => exact back
  | t => simp [Shadow.raw] at allowed


def Setup.halfThrough (P : Setup G v x l f c) (σ : Bits G v x l c) (R : V → Prop) :=
  Walk (cut G v).edge (fun z => R z ∧ Two (P.half σ) (f B) (f D) z) (x q) (x t)

def Setup.halfCut (P : Setup G v x l f c) (σ : Bits G v x l c) (u : V) :=
  ∀ R : V → Prop, P.halfThrough σ R → R u

theorem Setup.middle_pinch (P : Setup G v x l f c)
    (left : Link (cut G v).edge (P.half σ) (f A) (f C) (x p) a)
    (right : Link (cut G v).edge (P.half σ) (f A) (f C) (x s) b)
    (au : (cut G v).edge a u) (ub : (cut G v).edge u b) : P.halfCut σ u := by
  let w := fun k => Two (P.half σ) (f A) (f C) k ∨ k = u
  have m : Walk (cut G v).edge w (x p) a :=
    Fixed.stay_inside left (fun _ h => .inl h.ends)
  have n := (m.step (.inl au) (.inr rfl)).step (.inl ub) (.inl right.ends)
  intro R road
  obtain ⟨v',h,r,d⟩ := P.cross_meet n right road
  have dis : Two (P.half σ) (f A) (f C) v' → False := by
    rintro (m|m) <;> rcases d with k|k <;> exact nomatch P.chart.separate (m.symm.trans k)
  rcases h with (ac|rfl)|ac
  · exact (dis ac).elim
  · exact r
  · exact (dis ac).elim

theorem Setup.mid_pulse (P : Setup G v x l f c) (hs : P.live σ) (u : V) :
    pulseAt (P.history σ u) 5 ↔ runHit G v x f (P.half σ) 0 u := by
  obtain ⟨hd,sd⟩ := P.half_valid hs
  have step : Roles.Step (P.history σ u 5) (P.history σ u 6)
      (runHit G v x f (P.half σ) 0 u) :=
    Fixed.role5_step P.wheel hd (Twin.chart_of_same P.chart sd) hs.2 u 0 (by decide)
  constructor
  · intro pulse
    apply byContradiction
    intro no
    have e : P.history σ u 6 = Shadow.rev (P.history σ u 5) := by simpa [Roles.Step,no] using step
    change (P.history σ u 5 = A ∧ P.history σ u 6 = A) ∨
      (P.history σ u 5 = C ∧ P.history σ u 6 = D) at pulse
    rcases pulse with ⟨h,k⟩|⟨h,k⟩ <;> simp [h,k,Shadow.rev] at e
  · exact Roles.touched step

def selected (u z : Int) := (u = 2 ∧ z = 3) ∨ (u = 8 ∧ (z = 7 ∨ z = 9))

theorem Setup.record_key (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (e : P.innerStep fs σ i y z)
    (key : selected (P.coilLevel σ y) (P.coilLevel σ z))
    (uy : (cut G v).edge u y) (zu : (cut G v).edge z u) :
    let pair := P.history σ y 5 = D ∧ P.history σ z 5 = B ∨
                P.history σ y 5 = B ∧ P.history σ z 5 = D
    (P.alignedAt σ u → pair) ∧
    (pair → (runHit G v x f (P.half σ) 0 u ↔ ¬ P.alignedAt σ u)) := by
  obtain ⟨_,_,_,_,yz,_⟩ := P.inner_triangle surface e
  have out : P.owner u ≠ some i := fun h => P.not_three_owners uy yz zu h e.1 e.2.1
  have ad : mask c u ≠ (f B).1 := fun h => out (P.owners_along e.1 ((cut G v).symm uy) h)
  obtain ⟨mu,my⟩ := P.finite.2 _ _ uy
  have mz := (P.finite.2 _ _ zu).1
  obtain ⟨cu,au⟩ := P.ad_clock hs ad mu
  have odd' (r : Time → Ink) (o : r 0 = C) :
      innerLevel r ≠ 2 ∧ innerLevel r ≠ 8 := by
    simp only [innerLevel,o,reduceCtorEq,ite_false,oddLevel]
    split <;> split <;> first | decide | split <;> decide
  have first : P.history σ y 0 = B ∧ stamp (P.history σ y) 8 := by
    rcases P.seam_ends hs e.1 go my with p|p
    · exact p
    have h := odd' _ p.1
    exact (key.elim (fun m => h.1 m.1) (fun m => h.2 m.1)).elim
  have last := (P.seam_ends hs e.2.1 go mz).resolve_left
    (fun k => P.hist_ne hs yz 0 (first.1.trans k.1.symm))
  rw [← P.mid_pulse hs]
  exact forced_clock cu au (P.open_time hs my) (P.open_time hs mz) (P.time_ne hs uy)
    (P.time_ne hs ((cut G v).symm zu)) (P.time_ne hs yz) first.1 first.2 last.1 last.2 key

theorem Setup.forced_middle (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (e : P.innerStep fs σ i y z) (key : selected (P.coilLevel σ y) (P.coilLevel σ z)) :
    P.halfCut σ y ∧ P.halfCut σ z ∧
      ∃ a b, P.alignedAt σ a ∧ ¬ P.alignedAt σ b ∧
        (CyclicFace fs a y z ∨ CyclicFace fs a z y) ∧
        (CyclicFace fs b y z ∨ CyclicFace fs b z y) ∧
        Link (cut G v).edge (P.half σ) (f A) (f C) (x s) a ∧
        Link (cut G v).edge (P.half σ) (f A) (f C) (x p) b := by
  obtain ⟨a,b,sa,sb,ay,za,by',zb,fa,fb,_⟩ := P.reset_coil hs surface e
  obtain ⟨first,test⟩ := P.record_key hs surface go e key ay za
  have pair := first sa
  have miss := mt (test pair).mp (not_not.mpr sa)
  have hit := ((P.record_key hs surface go e key by' zb).2 pair).mpr sb
  have ac : Two (P.half σ) (f A) (f C) a := by
    rw [Two,← P.five_color_at hs (P.finite.2 _ _ ay).1]
    have n := P.hist_ne hs ay 5
    have m := Ne.symm (P.hist_ne hs za 5)
    cases eq : P.history σ a 5 with
    | A => exact .inl rfl
    | C => exact .inr rfl
    | B => grind only
    | D => grind only
  have right := P.middle_other hs (P.finite.2 _ _ ay).1 ac miss
  exact ⟨P.middle_pinch hit right by' ((cut G v).symm ay),
    P.middle_pinch hit right ((cut G v).symm zb) za,a,b,sa,sb,fa,fb,right,hit⟩

theorem Setup.level_range (P : Setup G v x l f c) (σ : Bits G v x l c) (y : V) :
    0 ≤ P.coilLevel σ y ∧ P.coilLevel σ y ≤ 9 := by
  unfold Setup.coilLevel innerLevel evenLevel oddLevel
  grind only

theorem Setup.level_cross (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    {es : List (V × V)} (loop : Travel (P.innerStep fs σ i) a a es)
    (nz : lineSum (P.debt σ true) es ≠ 0) (k : Int) (lo : 0 ≤ k) (hi : k ≤ 8) :
    ∃ y z, ((y,z) ∈ es ∨ (z,y) ∈ es) ∧ P.innerStep fs σ i y z ∧
      P.coilLevel σ y = k ∧ P.coilLevel σ z = k + 1 := by
  apply byContradiction
  intro no
  let ψ (x : V) := unitOf (k < P.coilLevel σ x)
  have diff {y z} (m : (y,z) ∈ es) (e : P.innerStep fs σ i y z) :
      P.debt σ true y z = ψ y - ψ z := by
    have f : ¬ (P.coilLevel σ y = k ∧ P.coilLevel σ z = k + 1) :=
      fun h => no ⟨y,z,.inl m,e,h⟩
    have b : ¬ (P.coilLevel σ z = k ∧ P.coilLevel σ y = k + 1) :=
      fun h => no ⟨z,y,.inr m,P.step_back e,h⟩
    have := P.inner_tick hs surface go e
    have := P.level_range σ y
    have := P.level_range σ z
    unfold ψ unitOf
    split <;> split <;> omega
  have total {l : List (V × V)} {u v} (t : Travel (P.innerStep fs σ i) u v l)
      (sub : l ⊆ es) : lineSum (P.debt σ true) l = ψ u - ψ v := by
    induction t with
    | here => simp [lineSum]
    | next e _ ih =>
      have eq := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      rw [line_cons,diff (sub List.mem_cons_self) e,eq]
      omega
  exact nz ((total loop (fun _ m => m)).trans (Int.sub_self _))

end Xinghan.Joint

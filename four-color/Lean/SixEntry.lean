import SixOrder

/-!
# 时刻 3 的入口至多在同一条边上

按 047、15 或 26、037 选定三个连续的角。047 在第三时刻
没有被命中，且它的所有邻点都没有被命中。037 此时为 D。
所以六角中只有剩下两个相邻位置能够进入根分量。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (runHit)
open Xinghan.Twin (K)
open Xinghan.Ten (Time Stamp Sparse Pair Avoid stamp height recent winding)
open Xinghan.TenLocal (norm)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color}
  {σ : Bits G v x l c} {i : K G v x l c} {a b : V}

open Xinghan.Flux (Surface)
variable {fs : List (Ten.Face V)} {d e g h : V}


theorem Setup.four_miss (P : Setup G v x l f c) (hs : P.live σ)
    (ab : P.collar i a b) (zero : stamp (P.history σ a) 0) (four : stamp (P.history σ a) 4) :
    ¬ runHit G v x f (P.start σ) 3 a ∧
    ∀ z, (cut G v).edge z a → ¬ runHit G v x f (P.start σ) 3 z := by
  have step := P.step_three hs a
  change P.history σ a 4 = D at four
  have notC : P.history σ a 3 ≠ C := by
    have clock := P.collar_clock hs ab
    exact fun h => (clock.sparse 0 zero).1 ((clock.marks 1).1.mp h)
  have miss : ¬ runHit G v x f (P.start σ) 3 a := by
    intro hit
    rcases Roles.touched step hit with m|m
    · simp [four] at m
    · exact notC m.1
  rw [Roles.Step,ite_eq_right miss,four] at step
  have isA : P.history σ a 3 = A := by
    cases w : P.history σ a 3 <;> simp [w,Shadow.rev] at step ⊢
  exact ⟨miss,fun _ edge h => miss (P.adj_hits hs 3 (by decide) edge (.inl isA) h)⟩

theorem Setup.sector_entry (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (sec : P.sector6 fs σ i a b d e g h)
    (z : V) (corner : z = a ∨ z = b ∨ z = d ∨ z = e ∨ z = g ∨ z = h)
    (hit : runHit G v x f (P.start σ) 3 z) : z = e ∨ z = g := by
  obtain ⟨R,am,_,dm,_⟩ := sec
  obtain ⟨ab,_,_,_,_,ha⟩ := P.turn6_edges surface R
  obtain ⟨off,near⟩ := P.four_miss hs ab ((am 0).mpr (.inl rfl)) ((am 4).mpr (.inr (.inl rfl)))
  rcases corner with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (off hit).elim
  · exact (near _ ((cut G v).symm ab.2.2.1) hit).elim
  · have eq : P.history σ _ 3 = D := (dm 3).mpr (.inr (.inl rfl))
    rcases Roles.touched (P.step_three hs _) hit with k|k <;> simp [eq] at k
  · exact .inl rfl
  · exact .inr rfl
  · exact (near _ ha.2.2.1 hit).elim

theorem Setup.sector_g (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (sec : P.sector6 fs σ i a b d e g h)
    (hit : runHit G v x f (P.start σ) 3 e ∨ runHit G v x f (P.start σ) 3 g) :
    Ten.endsOnly (stamp (P.history σ g)) ∨ Ten.middle (stamp (P.history σ g)) 3 := by
  obtain ⟨R,_,_,_,g₀,g₇⟩ := sec
  obtain ⟨_,_,_,eg,gh,_⟩ := P.turn6_edges surface R
  rcases Ten.same_side_form (P.collar_clock hs gh).sparse (P.collar_avoid hs gh) g₀ g₇ with m|m|m
  · exact .inl m
  · exact .inr m
  · obtain ⟨off,near⟩ := P.four_miss hs gh g₀ ((m 4).mpr (.inr (.inl rfl)))
    exact (hit.elim (near _ eg.2.2.1) off).elim

theorem Setup.g_hit_iff (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (sec : P.sector6 fs σ i a b d e g h) :
    runHit G v x f (P.start σ) 3 g ↔ Ten.endsOnly (stamp (P.history σ g)) := by
  constructor
  · intro hit
    refine (P.sector_g hs surface sec (.inr hit)).resolve_right ?_
    intro m
    have eq : P.history σ g 3 = D := (m 3).mpr (.inr (.inl rfl))
    rcases Roles.touched (P.step_three hs g) hit with k|k <;> simp [eq] at k
  · intro m
    have clock := P.collar_clock hs (P.turn6_edges surface sec.1).2.2.2.2.1
    have at3 : P.history σ g 3 = A :=
      not_not.mp (mt (clock.notA 1).mpr (by unfold recent; rw [m,m,m]; decide))
    have at4 : P.history σ g 4 = A :=
      not_not.mp (mt (clock.notA 2).mpr (by unfold recent; rw [m,m,m]; decide))
    apply byContradiction
    intro miss
    have step := P.step_three hs g
    rw [Roles.Step,ite_eq_right miss,at3,at4] at step
    contradiction

/-- 若 d 为 037，紧邻它的 e 在时刻 3 被命中，e 不能只在 5 读到 D。
    在同一三角面上第三点的首末两端会同时冲突。 -/
theorem Setup.entry_five (P : Setup G v x l f c) (hs : P.live σ)
    (de : P.collar i d e) (go : P.out σ i ≠ σ i)
    (dm : Ten.middle (stamp (P.history σ d)) 3)
    (at3 : P.history σ e 3 = A) (hit : runHit G v x f (P.start σ) 3 e) :
    ¬ stamp (P.history σ e) 5 := by
  intro five
  obtain ⟨y,own,yd,ey⟩ := de.2.2.2
  have m := (P.finite.2 _ _ yd).1
  have openY := P.open_time hs m
  have ec := P.collar_clock hs (P.collar_symm de)
  have dc := P.collar_clock hs de
  have off := mt (ec.notA 1).mp (not_not.mpr at3)
  obtain ⟨e₁,r⟩ := not_or.mp off
  obtain ⟨e₂,e₃⟩ := not_or.mp r
  have e₀ := (P.collar_pair hs de).1 0 ((dm 0).mpr (.inl rfl))
  have e₁A : P.history σ e 1 = A :=
    not_not.mp (mt (ec.notA 9).mpr
      (not_or.mpr ⟨(P.collar_avoid hs (P.collar_symm de)).2,not_or.mpr ⟨e₀,e₁⟩⟩))
  have e₂A : P.history σ e 2 = A :=
    not_not.mp (mt (ec.notA 0).mpr (not_or.mpr ⟨e₀,not_or.mpr ⟨e₁,e₂⟩⟩))
  have different := P.time_ne hs ey
  rcases P.seam_ends hs own go m with ⟨b,y₈⟩|⟨c,y₉⟩
  · have y₁ : P.history σ y 1 = C := (openY 0 (by decide)).2.mpr b
    have y₂ : stamp (P.history σ y) 2 := by
      have na : P.history σ y 2 ≠ A := fun h => different 2 (e₂A.trans h.symm)
      have nb : P.history σ y 2 ≠ B := fun h =>
        by have t : P.history σ y 1 = D := (openY 1 (by decide)).1.mp h; simp [y₁] at t
      have nc : P.history σ y 2 ≠ C := fun h =>
        by have t : P.history σ y 1 = B := (openY 1 (by decide)).2.mp h; simp [y₁] at t
      unfold stamp
      cases eq : P.history σ y 2 <;> first | exact (na eq).elim | exact (nb eq).elim | exact (nc eq).elim | rfl
    have win := openY.fill dc (P.time_ne hs ((cut G v).symm yd)) 4 (by decide)
      (by unfold recent; rw [dm,dm,dm]; decide)
    rcases win with k|k|k
    · exact (openY.gap 2 (by decide) y₂).2 k
    · exact different 5 (Eq.trans five (Eq.symm k))
    · exact (openY.gap 6 (by decide) k).2 y₈
  · have y₁ : stamp (P.history σ y) 1 := by
      have na : P.history σ y 1 ≠ A := fun h => different 1 (e₁A.trans h.symm)
      have nb : P.history σ y 1 ≠ B := fun h =>
        by have t : P.history σ y 0 = D := (openY 0 (by decide)).1.mp h; simp [c] at t
      have nc : P.history σ y 1 ≠ C := fun h =>
        by have t : P.history σ y 0 = B := (openY 0 (by decide)).2.mp h; simp [c] at t
      unfold stamp
      cases eq : P.history σ y 1 <;> first | exact (na eq).elim | exact (nb eq).elim | exact (nc eq).elim | rfl
    have y₃ : P.history σ y 3 = C := (openY.marks 1 (by decide)).1.mpr y₁
    have on := P.adj_hits hs 3 (by decide) ey (.inr y₃) hit
    have y₄ : stamp (P.history σ y) 4 := by
      rcases Roles.touched (P.step_three hs y) on with k|k
      · simp [y₃] at k
      exact k.2
    have avoid := P.collar_avoid hs (P.collar_symm de)
    have no6 : ¬ recent (stamp (P.history σ e)) 6 :=
      not_or.mpr ⟨(ec.sparse 5 five).1,not_or.mpr ⟨(ec.sparse 5 five).2,avoid.1⟩⟩
    rcases openY.fill ec different 6 (by decide) no6 with k|k|k
    · exact (openY.gap 4 (by decide) y₄).2 k
    · exact (openY.gap 7 (by decide) k).2 y₉
    · have no : P.history σ y 9 = B := (openY 8 (by decide)).1.mpr k
      change P.history σ y 9 = D at y₉
      exact nomatch no.symm.trans y₉

theorem Setup.e_hit_form (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (sec : P.sector6 fs σ i a b d e g h)
    (go : P.out σ i ≠ σ i) (hit : runHit G v x f (P.start σ) 3 e) :
    (∀ n, stamp (P.history σ e) n ↔ n = 1 ∨ n = 4) ∨
    (∀ n, stamp (P.history σ e) n ↔ n = 6) := by
  have dm := sec.2.2.2.1
  obtain ⟨_,_,de,eg,_⟩ := P.turn6_edges surface sec.1
  have pair := P.collar_pair hs de
  have off₀ := pair.1 0 ((dm 0).mpr (.inl rfl))
  have off₇ := pair.1 7 ((dm 7).mpr (.inr (.inr rfl)))
  have clock := P.collar_clock hs eg
  have av := P.collar_avoid hs eg
  rcases Roles.touched (P.step_three hs e) hit with ⟨p,q⟩|⟨p,q⟩
  · right
    have not5 := P.entry_five hs de go dm p hit
    have hi := (pair.2 4).resolve_left (by unfold recent; rw [dm,dm,dm]; decide)
    have off₄ : ¬ stamp (P.history σ e) 4 := fun m => nomatch q.symm.trans m
    have at6 : stamp (P.history σ e) 6 := (hi.resolve_left off₄).resolve_left not5
    have off := mt (clock.notA 1).mp (not_not.mpr p)
    obtain ⟨off₁,t⟩ := not_or.mp off
    obtain ⟨off₂,off₃⟩ := not_or.mp t
    intro n
    refine ⟨fun on => ?_,fun r => r.symm ▸ at6⟩
    have avoid (j) (no : ¬ stamp (P.history σ e) j) : n.val ≠ j.val :=
      fun k => no (Fin.ext k ▸ on)
    have n₀ := avoid 0 off₀
    have n₁ := avoid 1 off₁
    have n₂ := avoid 2 off₂
    have n₃ := avoid 3 off₃
    have n₄ := avoid 4 off₄
    have n₅ := avoid 5 not5
    have n₇ := avoid 7 off₇
    have n₈ := avoid 8 av.1
    have n₉ := avoid 9 av.2
    apply Fin.ext
    omega
  · left
    exact Ten.two_bands clock.sparse av off₀ off₇ (a := 1) (b := 4)
      ((clock.marks 1).1.mp p) q (by decide) (by decide) (by decide) (by decide)

theorem Setup.both_hit_form (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (sec : P.sector6 fs σ i a b d e g h)
    (eHit : runHit G v x f (P.start σ) 3 e) (gHit : runHit G v x f (P.start σ) 3 g) :
    (∀ n, stamp (P.history σ e) n ↔ n = 1 ∨ n = 4) ∧
    Ten.endsOnly (stamp (P.history σ g)) := by
  have gm := (P.g_hit_iff hs surface sec).mp gHit
  refine ⟨?_,gm⟩
  obtain ⟨_,_,de,eg,gh,_⟩ := P.turn6_edges surface sec.1
  have gClock := P.collar_clock hs gh
  have gA : P.history σ g 3 = A :=
    not_not.mp (mt (gClock.notA 1).mpr (by unfold recent; rw [gm,gm,gm]; decide))
  have gNe := P.hist_ne hs eg.2.2.1 3
  have dm := sec.2.2.2.1
  have pair := P.collar_pair hs de
  have off₀ := pair.1 0 ((dm 0).mpr (.inl rfl))
  have off₇ := pair.1 7 ((dm 7).mpr (.inr (.inr rfl)))
  have clock := P.collar_clock hs eg
  rcases Roles.touched (P.step_three hs e) eHit with ⟨p,q⟩|⟨p,q⟩
  · exact (gNe (p.trans gA.symm)).elim
  · exact Ten.two_bands clock.sparse (P.collar_avoid hs eg) off₀ off₇ (a := 1) (b := 4)
      ((clock.marks 1).1.mp p) q (by decide) (by decide) (by decide) (by decide)

end Xinghan.Joint

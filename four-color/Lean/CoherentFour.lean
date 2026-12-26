import TenLift
import ReturnWalsh

/-!
# AD 对边上的四步整数和

时刻集都避开 8、9，故相邻时刻集恰有一个含 0，恰有一个含 7。
若四边形上有三个连续长对，就必有一对相对顶点的时刻集相同。
反向边抵消，四边权和只能为零。否则至多一条边能取 +3。
-/

namespace Xinghan.Ten

open Classical
variable {U V W X : Stamp}

theorem Long.only (h : Long U) {a b : Time} (ne : a ≠ b) (ha : U a) (hb : U b) :
    ∀ i, U i ↔ i = a ∨ i = b := by
  intro i
  refine ⟨fun hi => ?_,?_⟩
  · let H : Stamp := fun j => j = a ∨ j = b
    let R : Stamp := fun j => U j ∧ ¬ H j
    have eq : U = fun j => H j ∨ R j := by
      funext j
      apply propext
      constructor
      · intro m
        by_cases e : H j
        · exact Or.inl e
        · exact Or.inr ⟨m,e⟩
      · rintro ((rfl|rfl)|m)
        · exact ha
        · exact hb
        · exact m.1
    have n := h.1
    rw [size,eq,mass_or _ (fun _ k m => m.2 k),mass_two _ ne (fun _ => Iff.rfl)] at n
    apply byContradiction
    intro miss
    have hi' : R i := ⟨hi,miss⟩
    have high : 0 < mass R (fun _ => 1) :=
      ReturnWalsh.sum_positive (fun j _ => by split <;> simp)
        ⟨i,List.mem_finRange i,by simp [hi']⟩
    omega
  · rintro (rfl|rfl)
    · exact ha
    · exact hb

theorem Long.partner (h : Long U) {j : Time} (hp : U j) :
    U (j+4) ∨ U (j+6) := by
  obtain ⟨a,r,s⟩ := h.2
  have ne : a ≠ a+4 := by
    intro e
    have v := add_four a
    rw [← e] at v
    omega
  rcases (h.only ne r s j).mp hp with e|e
  · exact Or.inl (e.symm ▸ s)
  · have n : j + 6 = a := by
      rw [e]
      apply Fin.ext
      simp [Fin.val_add]
      omega
    exact Or.inr (n.symm ▸ r)

theorem Long.excludes_seven (h : Long U) (z : U 0) : ¬ U 7 := by
  intro t
  have e := h.only (a := 0) (b := 7) (by decide) z t
  have k : U 4 ∨ U 6 := h.partner z
  rw [e,e] at k
  exact (by decide : ¬ ((4 : Time) = 0 ∨ 4 = (7 : Time)) ∧ ¬ ((6 : Time) = 0 ∨ 6 = (7 : Time)))
    |>.elim (fun a b => k.elim a b)

def Avoid (U : Stamp) := ¬ U 8 ∧ ¬ U 9

theorem zero_edge (uv : Pair U V) (au : Avoid U) (av : Avoid V) : U 0 ∨ V 0 := by
  have k : (U 8 ∨ U 9 ∨ U 0) ∨ (V 8 ∨ V 9 ∨ V 0) := uv.2 8
  simp [au.1,au.2,av.1,av.2] at k
  exact k

theorem seven_edge (uv : Pair U V) (au : Avoid U) (av : Avoid V) : U 7 ∨ V 7 := by
  have k : (U 7 ∨ U 8 ∨ U 9) ∨ (V 7 ∨ V 8 ∨ V 9) := uv.2 7
  simp [au.1,au.2,av.1,av.2] at k
  exact k

/-- 若一侧长对给出 0 和 6，另一侧禁用 4，则公共邻点只能取 3 和 7。 -/
theorem near_zero (hu : Long U) (uz : U 0) (us : U 6) (uv : Pair U V)
    (au : Avoid U) (av : Avoid V) (sv : Sparse V) (off : ¬ V 4) :
    ∀ i, V i ↔ i = 3 ∨ i = 7 := by
  have e := hu.only (a := 0) (b := 6) (by decide) uz us
  have v7 := (seven_edge uv au av).resolve_left (hu.excludes_seven uz)
  have none : ¬ (U 3 ∨ U 4 ∨ U 5) := by rw [e,e,e]; decide
  have cover : V 3 ∨ V 4 ∨ V 5 := (uv.2 3).resolve_left none
  have v5 : ¬ V 5 := fun k => (sv 5 k).2 v7
  have v3 := cover.resolve_right (not_or.mpr ⟨off,v5⟩)
  intro i
  constructor
  · intro m
    have miss (j) (no : ¬ V j) : i.val ≠ j.val := fun h => no (Fin.ext h ▸ m)
    have a := miss 0 (uv.1 0 uz)
    have b := miss 1 (fun k => (sv 1 k).2 v3)
    have c := miss 2 (fun k => (sv 2 k).1 v3)
    have d := miss 4 off
    have e' := miss 5 v5
    have f := miss 6 (uv.1 6 us)
    have g := miss 8 av.1
    have h := miss 9 av.2
    simp only [Fin.ext_iff]
    omega
  · rintro (rfl|rfl)
    · exact v3
    · exact v7

theorem near_seven (hu : Long U) (uo : U 1) (us : U 7) (uv : Pair U V)
    (au : Avoid U) (av : Avoid V) (sv : Sparse V) (off : ¬ V 3) :
    ∀ i, V i ↔ i = 0 ∨ i = 4 := by
  have e := hu.only (a := 1) (b := 7) (by decide) uo us
  have vz := (zero_edge uv au av).resolve_left (fun t => hu.excludes_seven t us)
  have none : ¬ (U 2 ∨ U 3 ∨ U 4) := by rw [e,e,e]; decide
  have cover : V 2 ∨ V 3 ∨ V 4 := (uv.2 2).resolve_left none
  have v2 : ¬ V 2 := (sv 0 vz).2
  have v4 := (cover.resolve_left v2).resolve_left off
  intro i
  constructor
  · intro m
    have miss (j) (no : ¬ V j) : i.val ≠ j.val := fun h => no (Fin.ext h ▸ m)
    have a := miss 1 (uv.1 1 uo)
    have b := miss 2 v2
    have c := miss 3 off
    have d := miss 5 (sv 4 v4).1
    have e' := miss 6 (sv 4 v4).2
    have f := miss 7 (uv.1 7 us)
    have g := miss 8 av.1
    have h := miss 9 av.2
    simp only [Fin.ext_iff]
    omega
  · rintro (rfl|rfl)
    · exact vz
    · exact v4

theorem long_diagonal (hu : Long U) (hv : Long V) (hw : Long W)
    (sv : Sparse V) (sx : Sparse X)
    (uv : Pair U V) (vw : Pair V W) (wx : Pair W X) (xu : Pair X U)
    (au : Avoid U) (av : Avoid V) (aw : Avoid W) (ax : Avoid X) :
    U = W ∨ V = X := by
  by_cases same : U = W
  · exact Or.inl same
  right
  have distinct {i j : Time} (ne : i ≠ j) (u : U i) (w : W i) (a : U j) : ¬ W j := by
    intro b
    apply same
    funext t
    exact propext ((hu.only ne u a t).trans (hw.only ne w b t).symm)
  rcases zero_edge uv au av with u|v
  · have w := (zero_edge vw av aw).resolve_left (uv.1 0 u)
    have p : U 4 ∨ U 6 := hu.partner u
    have q : W 4 ∨ W 6 := hw.partner w
    have b (Z : Stamp) (s : Sparse Z) (off : Avoid Z) (uz : Pair U Z) (wz : Pair W Z) :
        ∀ i, Z i ↔ i = 3 ∨ i = 7 := by
      rcases p with y|y
      · exact near_zero hw w (q.resolve_left (distinct (by decide) u w y)) wz aw off s (uz.1 4 y)
      · exact near_zero hu u y uz au off s (wz.1 4 (q.resolve_right (distinct (by decide) u w y)))
    funext t
    exact propext ((b V sv av uv (reverse_pair vw) t).trans
      (b X sx ax (reverse_pair xu) wx t).symm)
  · have n := hv.excludes_seven v
    have u := (seven_edge uv au av).resolve_right n
    have w := (seven_edge vw av aw).resolve_left n
    have p : U 1 ∨ U 3 := hu.partner u
    have q : W 1 ∨ W 3 := hw.partner w
    have b (Z : Stamp) (s : Sparse Z) (off : Avoid Z) (uz : Pair U Z) (wz : Pair W Z) :
        ∀ i, Z i ↔ i = 0 ∨ i = 4 := by
      rcases p with y|y
      · exact near_seven hu y u uz au off s (wz.1 3 (q.resolve_left (distinct (by decide) u w y)))
      · exact near_seven hw (q.resolve_right (distinct (by decide) u w y)) w wz aw off s (uz.1 3 y)
    funext t
    exact propext ((b V sv av uv (reverse_pair vw) t).trans
      (b X sx ax (reverse_pair xu) wx t).symm)

theorem small_or_long (U V : Stamp) :
    winding U V ≤ 2 ∨ (winding U V = 3 ∧ Long U ∧ Long V) := by
  have h := TenLocal.norm_range (height V - height U)
  unfold winding TenLocal.weight
  split
  · left; decide
  · split
    next e => exact Or.inr ⟨rfl,e.1,e.2.1⟩
    next => exact Or.inl h.2

theorem three_long (uv : Int) (vw wx xu : Int) (a b c d : Prop)
    (ab : uv ≤ 2 ∨ (uv = 3 ∧ a ∧ b)) (bc : vw ≤ 2 ∨ (vw = 3 ∧ b ∧ c))
    (cd : wx ≤ 2 ∨ (wx = 3 ∧ c ∧ d)) (da : xu ≤ 2 ∨ (xu = 3 ∧ d ∧ a))
    (big : 10 ≤ uv + vw + wx + xu) :
    (a ∧ b ∧ c) ∨ (b ∧ c ∧ d) ∨ (c ∧ d ∧ a) ∨ (d ∧ a ∧ b) := by
  rcases ab with al|⟨_,ha,hb⟩
  · rcases bc with bl|⟨_,hb,hc⟩
    · rcases cd with cl|⟨_,hc,hd⟩
      · rcases da with dl|⟨_,_,_⟩ <;> omega
      rcases da with dl|⟨_,_,ha⟩
      · omega
      exact Or.inr (Or.inr (Or.inl ⟨hc,hd,ha⟩))
    rcases cd with cl|⟨_,_,hd⟩
    · rcases da with dl|⟨_,hd,_⟩
      · omega
      exact Or.inr (Or.inl ⟨hb,hc,hd⟩)
    exact Or.inr (Or.inl ⟨hb,hc,hd⟩)
  rcases bc with bl|⟨_,_,hc⟩
  · rcases cd with cl|⟨_,hc,_⟩
    · rcases da with dl|⟨_,hd,_⟩
      · omega
      exact Or.inr (Or.inr (Or.inr ⟨hd,ha,hb⟩))
    exact Or.inl ⟨ha,hb,hc⟩
  exact Or.inl ⟨ha,hb,hc⟩

theorem four_bound (hu : Sparse U) (hv : Sparse V) (hw : Sparse W) (hx : Sparse X)
    (uv : Pair U V) (vw : Pair V W) (wx : Pair W X) (xu : Pair X U)
    (au : ¬ U 8 ∧ ¬ U 9) (av : ¬ V 8 ∧ ¬ V 9)
    (aw : ¬ W 8 ∧ ¬ W 9) (ax : ¬ X 8 ∧ ¬ X 9) :
    winding U V + winding V W + winding W X + winding X U < 10 := by
  apply Int.lt_of_not_ge
  intro big
  have d : U = W ∨ V = X := by
    rcases three_long _ _ _ _ _ _ _ _ (small_or_long U V) (small_or_long V W)
      (small_or_long W X) (small_or_long X U) big with h|h|h|h
    · exact long_diagonal h.1 h.2.1 h.2.2 hv hx uv vw wx xu au av aw ax
    · exact (long_diagonal h.1 h.2.1 h.2.2 hw hu vw wx xu uv av aw ax au).elim
        Or.inr (fun e => Or.inl e.symm)
    · exact (long_diagonal h.1 h.2.1 h.2.2 hx hv wx xu uv vw aw ax au av).imp Eq.symm Eq.symm
    · exact (long_diagonal h.1 h.2.1 h.2.2 hu hw xu uv vw wx ax au av aw).elim
        (fun e => Or.inr e.symm) Or.inl
  rcases d with rfl|rfl
  · have := winding_reverse U V
    have := winding_reverse U X
    omega
  · have := winding_reverse U V
    have := winding_reverse V W
    omega

end Xinghan.Ten

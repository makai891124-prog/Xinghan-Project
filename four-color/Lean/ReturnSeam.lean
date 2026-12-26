import ReturnMap
import ReturnWalsh

/-!
# 两条五步轨迹的双接缝约束

第 5 步与第 10 步的接缝均只用 B、C 两类各自的占用。
即使中途重新选择全部 AD 朝向，只要两段都受阻，就不可能反向连接同一对 BC 状态。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph Supports cut)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 back5 lanePin switchCube)
open Xinghan.Ten (Clock Follows weave tape Pair stamp)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c d : V → Color}

def AgreeBC (f : Ink → Color) (c d : V → Color) : Prop :=
  ∀ i, (c i = f B ↔ d i = f B) ∧ (c i = f C ↔ d i = f C)

theorem weave_two_seams {g h : Nat → Ink}
    (first : ∀ n, n < 5 → Follows (g n) (g (n+1)))
    (second : ∀ n, n < 5 → Follows (h n) (h (n+1)))
    (half : (g 5 = B ↔ h 0 = B) ∧ (g 5 = C ↔ h 0 = C))
    (back : (h 5 = B ↔ g 0 = B) ∧ (h 5 = C ↔ g 0 = C)) : Clock (weave g h) := by
  intro i
  change Follows _ _
  by_cases a : i.val < 4
  · have step : (i+1).val = i.val+1 := by simp [Fin.val_add]; omega
    rw [weave,weave,step,ite_eq_left (show i.val < 5 by omega),
      ite_eq_left (show i.val+1 < 5 by omega)]
    exact first _ (by omega)
  by_cases b : i.val = 4
  · have e : i = 4 := Fin.ext b
    subst i
    change Follows (g 4) (h 0)
    have z := first 4 (by decide)
    exact ⟨half.1.symm.trans z.1,half.2.symm.trans z.2⟩
  by_cases c : i.val < 9
  · have step : (i+1).val = i.val+1 := by simp [Fin.val_add]; omega
    rw [weave,weave,step,ite_eq_right (show ¬ i.val < 5 by omega),
      ite_eq_right (show ¬ i.val+1 < 5 by omega),show i.val+1-5 = i.val-5+1 by omega]
    exact second _ (by omega)
  have e : i = 9 := by apply Fin.ext; omega
  subst i
  change Follows (h 4) (g 0)
  have z := second 4 (by decide)
  exact ⟨back.1.symm.trans z.1,back.2.symm.trans z.2⟩

theorem no_seam (disk : Ten.Disk (cut G v).edge x) (w : Wheel G v x)
    (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c)
    (hd : Good G v d) (chd : Chart (d ∘ x) p f) (jamd : Stuck5 G v x f d)
    (across : AgreeBC f (back5 G v x f c l) d)
    (back : AgreeBC f (back5 G v x f d l) c) : False := by
  let trace := tape G v x f c d
  have clock (a) (m : a ∈ l) : Clock (trace a) :=
    weave_two_seams (fun n hn => Ten.links (Fixed.role5_step w hc ch jam a n hn))
      (fun n hn => Ten.links (Fixed.role5_step w hd chd jamd a n hn))
      (Ten.role_close_bc w hd chd jamd across m) (Ten.role_close_bc w hc ch jam back m)
  have pair (a b : V) (edge : (cut G v).edge a b) :
      Pair (stamp (trace a)) (stamp (trace b)) :=
    (clock a (hs.2 _ _ edge).1).pair (clock b (hs.2 _ _ edge).2)
      (Ten.tape_edge w hc ch jam hd chd jamd edge)
  refine Ten.integer_lift.impossible disk (fun i => stamp (trace i))
    (Ten.tape_rim w hc ch jam hd chd jamd) ?_
  intro a b k ab bk ka
  exact ⟨(clock a (hs.2 _ _ ab).1).sparse,(clock b (hs.2 _ _ bk).1).sparse,
    (clock k (hs.2 _ _ ka).1).sparse,pair _ _ ab,pair _ _ bk,pair _ _ ka⟩

theorem Setup.no_seam (P : Setup G v x l f c) (Q : Setup G v x l f d)
    (disk : Ten.Disk (cut G v).edge x) {σ : Bits G v x l c} {τ : Bits G v x l d}
    (j : Stuck5 G v x f (P.start σ)) (k : Stuck5 G v x f (Q.start τ))
    (across : AgreeBC f (P.half σ) (Q.start τ))
    (back : AgreeBC f (Q.half τ) (P.start σ)) : False := by
  have a := valid (pin := lanePin x l) P.proper σ
  have b := valid (pin := lanePin x l) Q.proper τ
  exact Joint.no_seam disk P.wheel P.finite a.1 (Twin.chart_of_same P.chart a.2.1) j
    b.1 (Twin.chart_of_same Q.chart b.2.1) k across back


/-- 输出在目标块中按目标块的同一批分量读出。 -/
noncomputable def Setup.asBits (_ : Setup G v x l f c) (y : V → Color) :=
  extract (cut G v).edge (lanePin x l) c y

theorem Setup.agree_of_bits (P : Setup G v x l f c)
    {y : V → Color} (cell : Cell (cut G v).edge (lanePin x l) c y)
    {σ : Bits G v x l c} (eq : ∀ i ∈ P.bc, P.asBits y i = σ i) :
    AgreeBC f y (P.start σ) := by
  have same : P.start (P.asBits y) = y := recover P.proper cell
  intro u
  by_cases yes : mask c u = (f B).1
  · have e : y u = P.start σ u := by
      rw [← same]
      cases g : tag (cut G v).edge (lanePin x l) c u with
      | none => simp [Setup.start,realize,g,BitFiber.read]
      | some i =>
        have o : P.owner u = some i := by simp [Setup.owner,yes,g]
        exact (P.bit_eq g).mpr (eq i (P.bc_iff.mpr ⟨u,o⟩))
    rw [e]
    exact ⟨Iff.rfl,Iff.rfl⟩
  · have uy : (y u).1 = (c u).1 := congrFun cell.2.2 u
    have us : (P.start σ u).1 = (c u).1 := rfl
    exact ⟨⟨fun h => (yes (uy.symm.trans (congrArg Prod.fst h))).elim,
        fun h => (yes (us.symm.trans (congrArg Prod.fst h))).elim⟩,
      ⟨fun h => (yes (uy.symm.trans ((congrArg Prod.fst h).trans P.pair.symm))).elim,
        fun h => (yes (us.symm.trans ((congrArg Prod.fst h).trans P.pair.symm))).elim⟩⟩

def Setup.fromTo (P : Setup G v x l f c) (_ : Setup G v x l f d) (σ : Bits G v x l c) :=
  Stuck5 G v x f (P.start σ) ∧ Cell (cut G v).edge (lanePin x l) d (P.half σ)

theorem Setup.no_reverse (P : Setup G v x l f c) (Q : Setup G v x l f d)
    (disk : Ten.Disk (cut G v).edge x) {σ : Bits G v x l c} {τ : Bits G v x l d}
    (j : P.fromTo Q σ) (k : Q.fromTo P τ)
    (across : ∀ i ∈ Q.bc, Q.asBits (P.half σ) i = τ i)
    (back : ∀ i ∈ P.bc, P.asBits (Q.half τ) i = σ i) : False :=
  P.no_seam Q disk j.1 k.1 (Q.agree_of_bits j.2 across) (P.agree_of_bits k.2 back)


open Xinghan.SignCube (character total sum_swap sum_scale total_congr character_zero)

variable {I J X Y : Type}

noncomputable def bothSum (M : List X) (N : List Y) (f : X → Y → Int) :=
  (M.map fun x => (N.map fun y => f x y).sum).sum

theorem both_product (M : List X) (N : List Y) (f : X → Int) (g : Y → Int) :
    (M.map f).sum * (N.map g).sum = bothSum M N (fun x y => f x * g y) := by
  unfold bothSum
  simp only [sum_scale]
  induction M with
  | nil => simp
  | cons x M ih => simp [Int.add_mul,ih]

theorem both_exchange {A D : Type} (M : List X) (N : List Y) (U : List A) (R : List D)
    (f : X → Y → A → D → Int) :
    bothSum M N (fun x y => bothSum U R (f x y)) =
      bothSum U R (fun a d => bothSum M N (fun x y => f x y a d)) := by
  unfold bothSum
  have one (x : X) :
      (N.map fun y => (U.map fun a => (R.map fun d => f x y a d).sum).sum).sum =
      (U.map fun a => (R.map fun d => (N.map fun y => f x y a d).sum).sum).sum := by
    rw [sum_swap N U (fun y a => (R.map fun d => f x y a d).sum)]
    exact congrArg List.sum (List.map_congr_left fun a _ => sum_swap N R (f x · a ·))
  simp only [one]
  rw [sum_swap M U (fun x a => (R.map fun d => (N.map fun y => f x y a d).sum).sum)]
  exact congrArg List.sum (List.map_congr_left fun a _ =>
    sum_swap M R (fun x d => (N.map fun y => f x y a d).sum))

noncomputable def blockSum (L : List I) (R : List J)
    (M : List (I → Bool)) (F : (I → Bool) → J → Bool) (s : I → Bool) (t : J → Bool) :=
  (M.map fun a => character L s a * character R t (F a)).sum

theorem opposed_zero {L : List I} {R : List J} (nd : L.Nodup) (nr : R.Nodup)
    (M : List (I → Bool)) (N : List (J → Bool))
    (F : (I → Bool) → J → Bool) (H : (J → Bool) → I → Bool)
    (apart : ∀ a ∈ M, ∀ b ∈ N, (∀ j ∈ R, F a j = b j) → (∀ i ∈ L, H b i = a i) → False) :
    bothSum (switchCube L) (switchCube R) (fun s t =>
      blockSum L R M F s t * blockSum R L N H t s) = 0 := by
  let k := fun s t a b =>
    character L s a * character R t (F a) * (character R t b * character L s (H b))
  have cross (s t) : blockSum L R M F s t * blockSum R L N H t s =
      bothSum M N (k s t) := both_product M N _ _
  simp only [cross]
  rw [both_exchange _ _ _ _ k]
  apply SignCube.sum_zero
  intro a ma
  apply SignCube.sum_zero
  intro b mb
  have pair : (fun s t => k s t a b) = fun s t =>
      character L (H b) s * character L a s * (character R (F a) t * character R b t) := by
    funext s t
    unfold k
    rw [SignCube.character_swap L s a,SignCube.character_swap R t (F a),
      SignCube.character_swap R t b,SignCube.character_swap L s (H b)]
    ac_rfl
  change bothSum (switchCube L) (switchCube R) (fun s t => k s t a b) = 0
  rw [pair,← both_product _ _ (fun s => character L (H b) s * character L a s)
    (fun t => character R (F a) t * character R b t)]
  change total L _ * total R _ = 0
  rw [SignCube.orthogonal L nd,SignCube.orthogonal R nr]
  by_cases h : ∀ j ∈ R, F a j = b j
  · rw [ite_eq_right (apart a ma b mb h),Int.zero_mul]
  · rw [ite_eq_right h,Int.mul_zero]


theorem head_zero {K L : List I} (nd : K.Nodup) (sub : L.Sublist K) (R : List J)
    (F : (I → Bool) → J → Bool) {s : I → Bool} (m : s ∈ switchCube L)
    (nz : ∃ i ∈ L, s i = true) :
    blockSum L R (switchCube K) F s (fun _ => false) = 0 := by
  refine Eq.trans ?_ (SignCube.walsh_one K nd s ?_)
  · apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    rw [character_zero,Int.mul_one,Int.one_mul]
    exact (ReturnWalsh.sub_character nd sub s (fun _ _ h => Fixed.cube_off m h) a).symm
  · obtain ⟨i,u,p⟩ := nz
    exact ⟨i,sub.subset u,p⟩

theorem no_bit {L : List I} {s : I → Bool} (m : s ∈ switchCube L)
    (hz : ¬ ∃ i ∈ L, s i = true) : s = fun _ => false := by
  funext i
  by_cases h : i ∈ L
  · exact Bool.eq_false_iff.mpr (fun g => hz ⟨i,h,g⟩)
  · exact Fixed.cube_off m h

theorem block_pos (K L : List I) (R : List J) (F : (I → Bool) → J → Bool) :
    0 < blockSum L R (switchCube K) F (fun _ => false) (fun _ => false) := by
  apply ReturnWalsh.sum_positive
  · intro a _
    simp [character_zero]
  · exact ⟨_,ReturnWalsh.has_zero K,by simp [character_zero]⟩

theorem opposed {K L : List I} {U R : List J} (nk : K.Nodup) (nu : U.Nodup)
    (sl : L.Sublist K) (sr : R.Sublist U)
    (F : (I → Bool) → J → Bool) (H : (J → Bool) → I → Bool)
    (apart : ∀ a ∈ switchCube K, ∀ b ∈ switchCube U, (∀ j ∈ R, F a j = b j) →
      (∀ i ∈ L, H b i = a i) → False) :
    ∃ s ∈ switchCube L, ∃ t ∈ switchCube R, (∃ i ∈ L, s i = true) ∧
      (∃ j ∈ R, t j = true) ∧
      blockSum L R (switchCube K) F s t * blockSum R L (switchCube U) H t s < 0 := by
  apply byContradiction
  intro no
  let p := fun s t =>
    blockSum L R (switchCube K) F s t * blockSum R L (switchCube U) H t s
  have zz : 0 < p (fun _ => false) (fun _ => false) :=
    Int.mul_pos (block_pos _ _ _ _) (block_pos _ _ _ _)
  have nn (s) (m : s ∈ switchCube L) (t) (n : t ∈ switchCube R) : 0 ≤ p s t := by
    unfold p
    by_cases x : ∃ i ∈ L, s i = true
    · by_cases y : ∃ j ∈ R, t j = true
      · exact Int.not_lt.mp (fun lt => no ⟨s,m,t,n,x,y,lt⟩)
      · rw [no_bit n y,head_zero nk sl R F m x,Int.zero_mul]
        exact Int.le_refl _
    · rw [no_bit m x]
      by_cases y : ∃ j ∈ R, t j = true
      · rw [head_zero nu sr L H n y,Int.mul_zero]
        exact Int.le_refl _
      · rw [no_bit n y]
        exact Int.le_of_lt zz
  have pos : 0 < bothSum (switchCube L) (switchCube R) p :=
    ReturnWalsh.sum_positive (fun s m => ReturnWalsh.sum_nonneg (nn s m))
      ⟨_,ReturnWalsh.has_zero L,ReturnWalsh.sum_positive (nn _ (ReturnWalsh.has_zero L))
        ⟨_,ReturnWalsh.has_zero R,zz⟩⟩
  exact (Int.ne_of_gt pos) (opposed_zero (nk.sublist sl) (nu.sublist sr) _ _ F H apart)

noncomputable def Setup.mixed (P : Setup G v x l f c) (Q : Setup G v x l f d) :=
  blockSum P.bc Q.bc (switchCube P.keys) (fun σ => Q.asBits (P.half σ))

/-- 两边全部起点都受阻且落入对方块时，两个非空 BC 方向的交叉相关必异号。
    两边 AD 位独立求和，不要求指定轨迹在中间的 AD 朝向一致。 -/
theorem Setup.opposite (P : Setup G v x l f c) (Q : Setup G v x l f d)
    (disk : Ten.Disk (cut G v).edge x)
    (fwd : ∀ σ, P.fromTo Q σ) (rev : ∀ τ, Q.fromTo P τ) :
    ∃ s ∈ switchCube P.bc, ∃ t ∈ switchCube Q.bc,
      (∃ i ∈ P.bc, s i = true) ∧ (∃ j ∈ Q.bc, t j = true) ∧
      P.mixed Q s t * Q.mixed P t s < 0 :=
  opposed P.key_nd Q.key_nd (List.filter_sublist) (List.filter_sublist)
    (fun σ => Q.asBits (P.half σ)) (fun τ => P.asBits (Q.half τ))
    (fun σ _ τ _ => P.no_reverse Q disk (fwd σ) (rev τ))


theorem Setup.blocked_across (P : Setup G v x l f c) (Q : Setup G v x l f d)
    (same : Same (lanePin x l) c d) (two : Twin.Split G v x l c d)
    (bad : ¬ Reduction.DoubleUse G v) (σ : Bits G v x l c) : P.fromTo Q σ := by
  have ok := valid (pin := lanePin x l) P.proper σ
  have jam : Stuck5 G v x f (P.start σ) := byContradiction fun h =>
    bad (Twin.first_witness P.wheel P.finite ok.1 (Twin.chart_of_same P.chart ok.2.1) h).2.2
  have m := (mem_block (Fixed.laneSupport x l) P.proper).mpr ok
  exact ⟨jam,(mem_block (Fixed.laneSupport x l) Q.proper).mp
    (Twin.lands_other P.wheel P.finite P.proper Q.proper P.chart P.pair same two m jam)⟩

theorem Setup.opposite_if_bad (P : Setup G v x l f c) (Q : Setup G v x l f d)
    (disk : Ten.Disk (cut G v).edge x) (same : Same (lanePin x l) c d)
    (two : Twin.Split G v x l c d) (bad : ¬ Reduction.DoubleUse G v) :
    ∃ s ∈ switchCube P.bc, ∃ t ∈ switchCube Q.bc,
      (∃ i ∈ P.bc, s i = true) ∧ (∃ j ∈ Q.bc, t j = true) ∧
      P.mixed Q s t * Q.mixed P t s < 0 :=
  P.opposite Q disk (P.blocked_across Q same two bad)
    (Q.blocked_across P (fun u h => (same u h).symm) (Twin.split_rev same two) bad)

end Xinghan.Joint

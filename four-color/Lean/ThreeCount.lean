import ThreeReadings
import FiberGlue

/-!
三种读数是在同一个着色集上取的。任意两种都能逐点恢复色名。
因此穿过同一着色的三组只有一项重叠。给出三种幂次与未被三组触及的余量之间的精确恒等式。
-/

namespace Xinghan.BitFiber

open Xinghan.Boundary (Color Proper)
open Xinghan.Kempe (Walk Two)
open Classical

variable {V : Type} {E : V → V → Prop} {pin : V → Prop}
  {c d : V → Color} {u v : V}

open Reading

variable {l : List V} {S : List (V → Color)} {b : V → Color}

def IsRow (c : V → Color) (r : Reading) (d : V → Color) := projection r d = projection r c

def Far (c d : V → Color) := ¬ IsRow c fst d ∧ ¬ IsRow c snd d ∧ ¬ IsRow c parity d

noncomputable def freeCount (support : ∀ i, ¬ pin i → i ∈ l) (E : V → V → Prop)
    (c : V → Color) (r : Reading) := (ids support E (rename r ∘ c)).length

theorem row_iff (r : Reading) (sc : Same pin b c) :
    (Proper E d ∧ Same pin b d ∧ IsRow c r d) ↔
      Cell E pin (rename r ∘ c) (rename r ∘ d) := by
  constructor
  · rintro ⟨hd,sd,same⟩
    exact ⟨rename_proper r hd,fun i h => congrArg _ ((sd i h).trans (sc i h).symm),same⟩
  · rintro ⟨hd,sd,same⟩
    have pr := rename_proper r hd
    rw [rename_comp] at pr
    exact ⟨pr,fun i h => (rename_inj r (sd i h)).trans (sc i h),same⟩

theorem row_count (support : ∀ i, ¬ pin i → i ∈ l) (full : Full E pin b S)
    (nd : S.Nodup) (m : c ∈ S) (r : Reading) :
    Sieve.count S (IsRow c r) = 2 ^ freeCount support E c r := by
  obtain ⟨hc,sc⟩ := (full c).mp m
  let R := Sieve.restrictTo S (IsRow c r)
  let T := block support E (rename r ∘ c)
  have inj : ∀ a b : V → Color, rename r ∘ a = rename r ∘ b → a = b :=
    fun a b e => funext fun i => rename_inj r (congrFun e i)
  have iffR (d : V → Color) : d ∈ R ↔ rename r ∘ d ∈ T := by
    rw [Clauses.mem_restrict,full,mem_block support (rename_proper r hc),← row_iff r sc,and_assoc]
  change R.length = _
  have heq : R.length = T.length := by
    apply Nat.le_antisymm
    · exact OrbitCount.size_le (nd.filter _) (fun d => rename r ∘ d) inj
        (fun d h => (iffR d).mp h)
    · exact OrbitCount.size_le (block_nd support _ _) (fun d => rename r ∘ d) inj
        (fun d h => (iffR _).mpr (by rw [rename_comp]; exact h))
  exact heq.trans (block_length _ _ _)

theorem count_push {X : Type} (P : X → Prop) (x : X) (L : List X) :
    Sieve.count (x :: L) P = Sieve.count L P + if P x then 1 else 0 := by
  by_cases h : P x <;> simp [Sieve.count,Sieve.restrictTo,h]

theorem three_split (c : V → Color) (S : List (V → Color)) :
    Sieve.count S (IsRow c fst) + Sieve.count S (IsRow c snd) +
      Sieve.count S (IsRow c parity) + Sieve.count S (Far c) =
    S.length + 2 * Sieve.count S (fun d => d = c) := by
  induction S with
  | nil => rfl
  | cons d S ih =>
    simp only [count_push,List.length_cons]
    by_cases eq : d = c
    · subst d
      simp only [Far,IsRow,not_true_eq_false,↓reduceIte,and_self] at *
      omega
    have fs : IsRow c fst d → ¬ IsRow c snd d := fun h k =>
      eq (projection_inj (r := fst) (s := snd) (by decide) h k)
    have fp : IsRow c fst d → ¬ IsRow c parity d := fun h k =>
      eq (projection_inj (r := fst) (s := parity) (by decide) h k)
    have sp : IsRow c snd d → ¬ IsRow c parity d := fun h k =>
      eq (projection_inj (r := snd) (s := parity) (by decide) h k)
    by_cases a : IsRow c fst d
    · simp only [Far,a,fs a,fp a,eq,not_true_eq_false,false_and,↓reduceIte]
      omega
    by_cases h : IsRow c snd d
    · simp [Far,a,h,sp h,eq]; omega
    by_cases k : IsRow c parity d <;> simp [Far,a,h,k,eq] <;> omega

theorem one_copy (nd : S.Nodup) (m : c ∈ S) : Sieve.count S (fun d => d = c) = 1 := by
  induction S with
  | nil => simp at m
  | cons d S ih =>
    rw [count_push]
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases h : d = c
    · subst d
      rw [Sieve.count_none (P := fun x => x = c) (fun _ k eq => fresh (eq ▸ k))]
      simp
    · rw [ih tail ((List.mem_cons.mp m).resolve_left (Ne.symm h))]
      simp [h]

theorem three_weights (support : ∀ i, ¬ pin i → i ∈ l) (full : Full E pin b S)
    (nd : S.Nodup) (m : c ∈ S) :
    let k := freeCount support E c
    2 ^ k fst + 2 ^ k snd + 2 ^ k parity + Sieve.count S (Far c) = S.length + 2 := by
  have eq := three_split c S
  rwa [row_count support full nd m,row_count support full nd m,row_count support full nd m,
    one_copy nd m,Nat.mul_one] at eq


noncomputable def volume (support : ∀ i, ¬ pin i → i ∈ l) (E : V → V → Prop) (c : V → Color) :=
  let k := freeCount support E c
  2 ^ k fst + 2 ^ k snd + 2 ^ k parity - (2 : Nat)

theorem volume_eq (support : ∀ i, ¬ pin i → i ∈ l) (full : Full E pin b S)
    (nd : S.Nodup) (m : c ∈ S) :
    volume support E c + Sieve.count S (Far c) = S.length := by
  have h := three_weights support full nd m
  have le := Sieve.count_le S (Far c)
  unfold volume
  dsimp only at *
  omega

theorem near_common (full : Full E pin b S) (mc : c ∈ S) (md : d ∈ S) (h : ¬ Far c d) :
    Common E pin c d := by
  obtain ⟨hc,sc⟩ := (full c).mp mc
  obtain ⟨hd,sd⟩ := (full d).mp md
  refine ⟨hc,hd,fun i m => (sd i m).trans (sc i m).symm,?_⟩
  apply byContradiction
  intro no
  exact h ⟨fun e => no ⟨fst,e.symm⟩,fun e => no ⟨snd,e.symm⟩,fun e => no ⟨parity,e.symm⟩⟩

theorem union_short {X : Type} {U : List X} {P Q : X → Prop}
    (h : Sieve.count U P + Sieve.count U Q < U.length) :
    ∃ y ∈ U, ¬ P y ∧ ¬ Q y := by
  apply byContradiction
  intro no
  have cover : ∀ y ∈ U, P y ∨ Q y := by
    intro y m
    exact or_iff_not_imp_left.mpr (fun p => byContradiction fun q => no ⟨y,m,p,q⟩)
  have h' := Sieve.count_union U P Q
  rw [Sieve.count_all cover] at h'
  omega

/-- 只要总阻挡数严格小于穿过起点的三个分块的并集，就有真实可达的出口。 -/
theorem local_escape (support : ∀ i, ¬ pin i → i ∈ l) (full : Full E pin b S)
    (nd : S.Nodup) (mc : c ∈ S) {P : (V → Color) → Prop}
    (lt : Sieve.count S P < volume support E c) :
    ∃ d ∈ S, Common E pin c d ∧ Chain E (Actual E pin) c d ∧ ¬ P d := by
  have eq := volume_eq support full nd mc
  obtain ⟨d,md,h,k⟩ := union_short
    (show Sieve.count S (Far c) + Sieve.count S P < S.length by omega)
  have reach := near_common full mc md h
  exact ⟨d,md,reach,Common.connect support reach,k⟩

/-- 两组并集大小之和超过全集就有公共中转点。每段可在选定的一个投影内完成。 -/
theorem two_groups (support : ∀ i, ¬ pin i → i ∈ l) (full : Full E pin b S)
    (nd : S.Nodup) (mc : c ∈ S) (md : d ∈ S)
    (large : S.length < volume support E c + volume support E d) :
    (∃ f ∈ S, Common E pin c f ∧ Common E pin f d) ∧ Chain E (Actual E pin) c d := by
  have a := volume_eq support full nd mc
  have z := volume_eq support full nd md
  obtain ⟨f,mf,h,k⟩ := union_short
    (show Sieve.count S (Far c) + Sieve.count S (Far d) < S.length by omega)
  have left := near_common full mc mf h
  have right := near_common full mf md (fun far => k
    ⟨fun eq => far.1 eq.symm,fun eq => far.2.1 eq.symm,fun eq => far.2.2 eq.symm⟩)
  exact ⟨⟨f,mf,left,right⟩,(left.connect support).append (right.connect support)⟩



open Xinghan.Shadow (Seat)
open Xinghan.Reduction (Graph cut DoubleUse)
variable {x : Seat → V} {rs : List (V → Color)} {G : Graph V}

/-- 用所有投影层的真实容斥总数与起点的三组并集比较。
    第一位分层只用来计数一次，随后从起点沿实际分量换色。 -/
theorem escape_from_count (hs : EdgeTable E l)
    (support : ∀ i, ¬ pin i → i ∈ l) (rep : Reps E pin b rs)
    (hc : Proper E c) (sc : Same pin b c)
    (lt : (rs.map fun a => covered support E a (tests E l x b)).sum <
      (volume support E c : Int)) :
    ∃ d, Proper E d ∧ Same pin b d ∧ Chain E (Actual E pin) c d ∧ ¬ Jam E x b d := by
  rw [total_count hs] at lt
  obtain ⟨full,nd,_⟩ := decompose support rep
  obtain ⟨d,m,_,path,free⟩ := local_escape support full nd ((full c).mpr ⟨hc,sc⟩)
    (P := Jam E x b) (by omega)
  exact ⟨d,((full d).mp m).1,((full d).mp m).2,path,free⟩

/-- 即使仅有一份联合检验出口，在每个起点的三组并集超过一半时，
    每份同边界的着色都能经保边界操作到达它。 -/
theorem escape_from_any (support : ∀ i, ¬ pin i → i ∈ l) (full : Full E pin b S)
    (nd : S.Nodup) (large : ∀ d ∈ S, S.length < 2 * volume support E d)
    (gap : Gap E pin x b) :
    ∃ d ∈ S, ¬ Jam E x b d ∧ ∀ c ∈ S, Chain E (Actual E pin) c d := by
  obtain ⟨d,hd,sd,ok⟩ := gap
  have md := (full d).mpr ⟨hd,sd⟩
  refine ⟨d,md,ok,fun c mc => (two_groups support full nd mc md ?_).2⟩
  have a := large c mc
  have z := large d md
  omega

theorem count_wins (w : Fixed.Wheel G v x) (rim : ∀ j, pin (x j))
    (eq : b (x .p) = b (x .r)) (hs : EdgeTable (cut G v).edge l)
    (support : ∀ i, ¬ pin i → i ∈ l) (rep : Reps (cut G v).edge pin b rs)
    (hc : Fixed.Good G v c) (sc : Same pin b c)
    (lt : (rs.map fun a => covered support (cut G v).edge a (tests (cut G v).edge l x b)).sum <
      (volume support (cut G v).edge c : Int)) : DoubleUse G v := by
  obtain ⟨d,hd,sd,_,ok⟩ := escape_from_count hs support rep hc sc lt
  exact gap_wins w rim eq ⟨d,hd,sd,ok⟩


end Xinghan.BitFiber

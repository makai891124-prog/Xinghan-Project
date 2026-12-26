import CoherentSquare
import CoherentWire

/-!
# 四边对边与异步密度

每份走满两轮的起点至少需要两位各自提供 +5。若没有活跃负自环，
每位上的活跃态沿异步更新单射到静止态。这两种计数迫使至少四位。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.Twin (K)
open Xinghan.CoherentTrap (Edge fire)
open Xinghan.Sieve (count restrictTo)
open Xinghan.BitFiber (count_push)
open Xinghan.Flux (Surface)

section

variable {X I : Type}

theorem density_count_le {p q : X → Prop} {xs : List X}
    (sub : ∀ x ∈ xs, p x → q x) :
    count xs p ≤ count xs q ∧
    (count xs p = count xs q → ∀ x ∈ xs, q x → p x) := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons x xs ih =>
    obtain ⟨le,eq⟩ := ih (fun y m => sub y (List.mem_cons_of_mem _ m))
    have e := sub x List.mem_cons_self
    rw [count_push,count_push]
    constructor
    · by_cases h : p x
      · simp [h,e h,le]
      · simp [h]; omega
    · intro exactCount y m hy
      rcases List.mem_cons.mp m with rfl|my
      · by_cases h : p y
        · exact h
        · simp [hy,h] at exactCount
          omega
      · apply eq _ y my hy
        by_cases h : p x
        · simpa [h,e h] using exactCount
        · simp [h] at exactCount; omega

theorem density_add (xs : List X) (f g : X → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem density_swap (xs : List X) (L : List I) (r : X → I → Prop) :
    (xs.map (fun s => count L (r s))).sum =
      (L.map (fun i => count xs (fun s => r s i))).sum := by
  have zero (xs : List X) : (xs.map (fun _ => (0 : Nat))).sum = 0 := by
    induction xs <;> simp_all
  have mark (f : X → Prop) :
      (xs.map (fun s => if f s then 1 else 0)).sum = count xs f := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.sum_cons,ih,count_push,Nat.add_comm]
  induction L with
  | nil => exact zero xs
  | cons i L ih =>
    simp only [count_push,List.map_cons,List.sum_cons]
    rw [density_add xs (fun s => count L (r s)) (fun s => if r s i then 1 else 0),
      ih,mark (fun s => r s i),Nat.add_comm]

theorem density_lower {k : Nat} {xs : List X} {f : X → Nat}
    (h : ∀ s ∈ xs, k ≤ f s) :
    k * xs.length ≤ (xs.map f).sum ∧
    ((xs.map f).sum = k * xs.length → ∀ s ∈ xs, f s = k) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨lo,eq⟩ := ih (fun s m => h s (List.mem_cons_of_mem _ m))
    have atX := h x List.mem_cons_self
    rw [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro sat s m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · exact eq (by omega) _ m

theorem density_upper {k : Nat} {xs : List X} {f : X → Nat}
    (h : ∀ s ∈ xs, 2 * f s ≤ k) :
    2 * (xs.map f).sum ≤ xs.length * k ∧
    (2 * (xs.map f).sum = xs.length * k → ∀ s ∈ xs, 2 * f s = k) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨lo,eq⟩ := ih (fun s m => h s (List.mem_cons_of_mem _ m))
    have atX := h x List.mem_cons_self
    rw [List.length_cons,Nat.succ_mul xs.length k,List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro sat s m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · exact eq (by omega) _ m

noncomputable def toggleAt (i : I) (x : I → Bool) := ReturnOrder.set i (!x i) x

theorem toggle_inverse (i : I) (x : I → Bool) : toggleAt i (toggleAt i x) = x := by
  funext j
  by_cases e : j = i
  · subst j
    simp [toggleAt,ReturnOrder.set_at]
  · rw [toggleAt,ReturnOrder.set_off _ _ e,toggleAt,ReturnOrder.set_off _ _ e]

theorem density_split (xs : List X) (p : X → Prop) :
    count xs p + count xs (fun x => ¬ p x) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [count_push,count_push,List.length_cons]
    by_cases h : p x <;> simp [h] <;> omega

variable {F : (I → Bool) → I → Bool} {T : (I → Bool) → Prop}
  {xs : List (I → Bool)} {L : List I} {i : I}

/-- 无负自环意味着每个活跃状态写回一位后，此位立刻稳定。 -/
theorem density_injection (closed : ∀ x, T x → ∀ i ∈ L, T (fire F x i)) (mi : i ∈ L)
    (no : ∀ b, ¬ Edge L F T i b i (!b)) {x : I → Bool} (h : T x) (on : x i ≠ F x i) :
    T (toggleAt i x) ∧ toggleAt i x i = F (toggleAt i x) i := by
  have out : F x i = !x i := alt_value on
  have eq : toggleAt i x = fire F x i := by rw [toggleAt,← out]
  rw [eq]
  have stay := closed _ h _ mi
  refine ⟨stay,?_⟩
  rw [show fire F x i i = F x i from ReturnOrder.set_at _ _ _]
  exact byContradiction fun ne => no (x i) ⟨mi,mi,x,h,stay,rfl,on,out,ne,.inl rfl⟩

theorem density_column (closed : ∀ x, T x → ∀ i ∈ L, T (fire F x i)) (mi : i ∈ L)
    (no : ∀ b, ¬ Edge L F T i b i (!b)) (nd : xs.Nodup) (table : ∀ s, s ∈ xs ↔ T s) :
    2 * count xs (fun s => s i ≠ F s i) ≤ xs.length ∧
    (2 * count xs (fun s => s i ≠ F s i) = xs.length →
      ∀ s, T s → T (toggleAt i s) ∧ F (toggleAt i s) i = F s i) := by
  let src := fun s : I → Bool => s i ≠ F s i
  let A := restrictTo xs src
  let B := restrictTo xs (fun s => ¬ src s)
  have na : A.Nodup := nd.filter _
  have inj : Function.Injective (toggleAt i) :=
    fun {x y} eq => (toggle_inverse i x).symm.trans
      ((congrArg (toggleAt i) eq).trans (toggle_inverse i y))
  have ndM : (A.map (toggleAt i)).Nodup :=
    List.pairwise_map.mpr (na.imp fun ne he => ne (inj he))
  have land : A.map (toggleAt i) ⊆ B := by
    intro t m
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
    obtain ⟨g,e⟩ := Clauses.mem_restrict.mp ms
    obtain ⟨inT,off⟩ := density_injection closed mi no ((table s).mp g) e
    exact Clauses.mem_restrict.mpr ⟨(table _).mpr inT,fun ne => ne off⟩
  have le := ndM.length_le_of_subset land
  rw [List.length_map] at le
  have sum : A.length + B.length = xs.length := density_split xs src
  change 2 * A.length ≤ xs.length ∧ (2 * A.length = xs.length → _)
  refine ⟨by omega,?_⟩
  intro tight s ts
  by_cases active : s i ≠ F s i
  · obtain ⟨inT,eq⟩ := density_injection closed mi no ts active
    exact ⟨inT,eq.symm.trans ((ReturnOrder.set_at _ _ _).trans (alt_value active).symm)⟩
  have bs : s ∈ B := Clauses.mem_restrict.mpr ⟨(table s).mpr ts,active⟩
  have ms : s ∈ A.map (toggleAt i) := by
    apply byContradiction
    intro miss
    have nb : (s :: A.map (toggleAt i)).Nodup := List.nodup_cons.mpr ⟨miss,ndM⟩
    have sub : s :: A.map (toggleAt i) ⊆ B := by
      intro z mz
      exact (List.mem_cons.mp mz).elim (fun e => e.symm ▸ bs) (fun q => land q)
    have lt := nb.length_le_of_subset sub
    rw [List.length_cons,List.length_map] at lt
    omega
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp ms
  obtain ⟨m,on⟩ := Clauses.mem_restrict.mp mt
  have eq : toggleAt i t i = F (toggleAt i t) i := not_not.mp active
  rw [toggle_inverse]
  exact ⟨(table _).mp m,(alt_value on).trans ((ReturnOrder.set_at _ _ _).symm.trans eq)⟩

theorem trap_density (init : ∃ s, T s) (closed : ∀ x, T x → ∀ i ∈ L, T (fire F x i))
    (no : ∀ i ∈ L, ∀ b, ¬ Edge L F T i b i (!b))
    (nd : xs.Nodup) (table : ∀ s, s ∈ xs ↔ T s)
    (two : ∀ s, T s → 2 ≤ count L (fun i => s i ≠ F s i)) :
    4 ≤ L.length ∧
    (L.length = 4 → ∀ s, T s →
      count L (fun i => s i ≠ F s i) = 2 ∧
      ∀ i ∈ L, T (toggleAt i s) ∧ F (toggleAt i s) i = F s i) := by
  let R := fun s i => s i ≠ F s i
  let row := fun s => count L (R s)
  let col := fun i => count xs (fun s => R s i)
  have eq : (xs.map row).sum = (L.map col).sum := density_swap xs L R
  obtain ⟨lo,rows⟩ := density_lower (xs := xs) (k := 2) (f := row)
    (fun s m => two s ((table s).mp m))
  obtain ⟨hi,cols⟩ := density_upper (xs := L) (k := xs.length) (f := col)
    (fun i m => (density_column closed m (no i m) nd table).1)
  obtain ⟨s,h⟩ := init
  have pos := List.length_pos_of_mem ((table _).mpr h)
  have lower : 4 ≤ L.length := Nat.le_of_mul_le_mul_right (by omega) pos
  refine ⟨lower,?_⟩
  intro four s ts
  rw [four] at hi cols
  exact ⟨rows (by omega) s ((table _).mpr ts),fun i m =>
    (density_column closed m (no i m) nd table).2 (cols (by omega) i m) _ ts⟩

end

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color}
  {fs : List (Ten.Face V)} {σ : Bits G v x l c} {T : Bits G v x l c → Prop}

/-- 总和为 10 且每位最多承担 5，至少两位取 +5，且这些位必活跃。 -/
theorem Setup.square_two (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (square : ∀ i ∈ P.bc, P.square fs i) :
    2 ≤ count P.bc (fun i => P.net fs σ i = 5) ∧
    2 ≤ count P.bc (fun i => σ i ≠ P.out σ i) ∧
    (count P.bc (fun i => σ i ≠ P.out σ i) = 2 →
      ∀ i ∈ P.bc, P.net fs σ i = if σ i ≠ P.out σ i then 5 else 0) := by
  let g := fun i => if i ∈ P.bc then P.net fs σ i else 0
  have eq (i) (m : i ∈ P.bc) : g i = P.net fs σ i := ite_eq_left m
  have same : P.bc.map g = P.bc.map (P.net fs σ) := List.map_congr_left eq
  have ten : (P.bc.map g).sum = 10 := by
    rw [same]
    exact P.partition_ten h surface (fun _ _ => 0)
  have range (i) : g i = 5 ∨ g i = 0 ∨ g i = -5 := by
    by_cases m : i ∈ P.bc
    · rw [eq i m]
      have vals := P.square_range h surface (square _ m)
      omega
    · simp [g,m]
  rw [net_units P.bc g range,Sieve.count_congr (P := fun i => g i = 5)
      (Q := fun i => P.net fs σ i = 5) (fun i m => by rw [eq i m])] at ten
  have needed : 2 ≤ count P.bc (fun i => P.net fs σ i = 5) := by omega
  obtain ⟨le,back⟩ := density_count_le (xs := P.bc)
    (p := fun i => P.net fs σ i = 5) (q := fun i => σ i ≠ P.out σ i)
    (fun i _ val stay => by have z := P.net_zero fs stay.symm; omega)
  refine ⟨needed,Nat.le_trans needed le,?_⟩
  intro tight i m
  split
  next on => exact back (Nat.le_antisymm le (Nat.le_trans (Nat.le_of_eq tight) needed)) i m on
  next off => exact P.net_zero fs (not_not.mp off).symm


/-- 任意非空异步闭集的密度界。取等时，单独翻转任一 BC 位仍在此集合中，
而该位的输出不依赖自己的输入。活跃位恰有两个，各自承担 +5。 -/
theorem Setup.square_density (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (square : ∀ i ∈ P.bc, P.square fs i)
    (init : ∃ s, T s) (live : ∀ s, T s → P.live s)
    (closed : ∀ s, T s → ∀ i ∈ P.bc, T (fire P.out s i))
    (no : ∀ i ∈ P.bc, ∀ b, ¬ Edge P.bc P.out T i b i (!b)) :
    4 ≤ P.bc.length ∧
    (P.bc.length = 4 → ∀ s, T s →
      count P.bc (fun i => s i ≠ P.out s i) = 2 ∧
      ∀ i ∈ P.bc, (P.net fs s i = if s i ≠ P.out s i then 5 else 0) ∧
        T (toggleAt i s) ∧ P.out (toggleAt i s) i = P.out s i) := by
  let xs := restrictTo (Fixed.switchCube P.keys) T
  have nd : xs.Nodup := (Fixed.cube_nodup P.key_nd).filter _
  have table (s) : s ∈ xs ↔ T s := by
    unfold xs
    rw [Clauses.mem_restrict]
    exact ⟨And.right,fun h => ⟨Fixed.cube_total P.key_mem s,h⟩⟩
  obtain ⟨lo,tight⟩ := trap_density init closed no nd table
    (fun s ts => (P.square_two (live s ts) surface square).2.1)
  refine ⟨lo,?_⟩
  intro four s ts
  obtain ⟨two,turn⟩ := tight four s ts
  exact ⟨two,fun i m => ⟨(P.square_two (live s ts) surface square).2.2 two i m,turn _ m⟩⟩

theorem Setup.square_self (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (square : ∀ i ∈ P.bc, P.square fs i)
    (init : ∃ s, T s) (live : ∀ s, T s → P.live s)
    (closed : ∀ s, T s → ∀ i ∈ P.bc, T (fire P.out s i))
    (few : P.bc.length < 4) :
    ∃ i ∈ P.bc, ∃ b, Edge P.bc P.out T i b i (!b) := by
  apply byContradiction
  intro miss
  exact Nat.not_lt_of_ge (P.square_density surface square init live closed
    (fun i m b h => miss ⟨i,m,b,h⟩)).1 few


theorem toggle_spans {I : Type} {L : List I} {s t : I → Bool} {U : (I → Bool) → Prop}
    (all : ∀ y, U y → ∀ i ∈ L, U (toggleAt i y)) (inU : U s)
    (off : ReturnOrder.Frozen L s t) : U t := by
  induction L generalizing s with
  | nil =>
    have eq : t = s := funext fun k => off k (by simp)
    exact eq.symm ▸ inU
  | cons i L ih =>
    have tail := fun y hy k m => all y hy k (List.mem_cons_of_mem i m)
    by_cases eq : t i = s i
    · refine ih tail inU ?_
      intro k m
      by_cases ki : k = i
      · exact ki.symm ▸ eq
      · exact off k (by simp [ki,m])
    · refine ih tail (all s inU i List.mem_cons_self) ?_
      intro k m
      by_cases ki : k = i
      · subst k
        exact (alt_value (Ne.symm eq)).trans (ReturnOrder.set_at _ _ _).symm
      · exact (off k (by simp [ki,m])).trans (ReturnOrder.set_off _ _ ki).symm

/-- 四位取等时，T 包含穿过每个成员的完整 BC 切片。
    沿任一位翻转，这一位的净量在 0 和 +5 之间交换。 -/
theorem Setup.square_saturated (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (square : ∀ i ∈ P.bc, P.square fs i)
    (live : ∀ s, T s → P.live s)
    (closed : ∀ s, T s → ∀ i ∈ P.bc, T (fire P.out s i))
    (no : ∀ i ∈ P.bc, ∀ b, ¬ Edge P.bc P.out T i b i (!b))
    (four : P.bc.length = 4) (incl : T σ) :
    (∀ τ, ReturnOrder.Frozen P.bc σ τ → T τ) ∧
    ∀ i ∈ P.bc, P.net fs σ i + P.net fs (toggleAt i σ) i = 5 := by
  have exactFour := (P.square_density surface square ⟨_,incl⟩ live closed no).2 four
  refine ⟨fun _ off => toggle_spans (fun s h i m => ((exactFour s h).2 i m).2.1) incl off,?_⟩
  intro i m
  obtain ⟨net,other,out⟩ := (exactFour _ incl).2 i m
  have net' := ((exactFour _ other).2 i m).1
  rw [net,net',out,show toggleAt i σ i = !σ i from ReturnOrder.set_at _ _ _]
  cases σ i <;> cases P.out σ i <;> decide

end Xinghan.Joint

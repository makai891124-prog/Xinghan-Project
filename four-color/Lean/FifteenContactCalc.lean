import FifteenContactBound

/-!
布尔复核器的可靠性。只读无重复的多项式幂表和次数。
-/
namespace Xinghan.Marked.Contact

open Q
variable {n m : Nat} {D k : Int} {l : Cloud n} {p : P}

def exps : {n : Nat} → Powers n → List Nat
  | _, .nil => []
  | _, .cons v t => v :: exps t

theorem under (w : Powers n) : (exps w).all (fun i => decide (i ≤ 3)) = true ↔
    underFour w := by
  induction w with
  | nil => simp [exps,underFour]
  | cons i t ih => simp [exps,underFour,ih]

def tidy (l : Cloud n) (m : Nat) : Bool :=
  decide (((l.map Prod.fst).map exps).Nodup) &&
  l.all fun w => (exps w.1).all (fun i => decide (i ≤ 3)) && decide (wt w.1 + m ≤ 3*n)

theorem originals {xs : List (Powers n)} (h : (xs.map exps).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun r => h.1 (List.mem_map_of_mem r),ih h.2⟩

theorem tidy_ok (h : tidy l m = true) : (l.map Prod.fst).Nodup ∧ bounded l m := by
  simp only [tidy,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨?_,?_⟩
  · have nd := h.1
    exact originals nd
  intro e c mem
  obtain ⟨r,w⟩ := h.2 (e,c) mem
  exact ⟨(under e).mp (List.all_eq_true.mpr fun i u => decide_eq_true_eq.mpr (r i u)),w⟩

def sees (l : Cloud n) (m : Nat) (base : Q) :=
  l.any fun w => decide (wt w.1 + m = 3*n) && decide (w.2 ≠ 0) && decide (w.2 ≠ base)

theorem sees_iff (h : tidy l m = true) (c : Q) :
    sees l m c = true ↔ ∃ v, atTop l m v ∧ exp v ≠ c := by
  obtain ⟨nd,f⟩ := tidy_ok h
  simp only [sees,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨w,d⟩,mem,⟨sz,nz⟩,q⟩
    cases d with
    | dark => exact (nz rfl).elim
    | exp v => exact ⟨v,⟨w,nd,f,mem,sz,nz⟩,q⟩
  rintro ⟨v,⟨w,_,_,mem,sz,nz⟩,q⟩
  exact ⟨(w,exp v),mem,⟨sz,nz⟩,q⟩

theorem sees_vary (h : tidy l m = true) : sees l m (exp p) = true ↔ varyAt l m p := by
  rw [sees_iff h]
  simp [varyAt]

def valid (D : Int) (l : Cloud n) (m : Nat) :=
  tidy l m && sees l m 0 && decide (D ≤ (m : Int)+3) &&
    decide (D = (m : Int)+3 → ¬ sees l m (exp .z) = true)

theorem valid_ok (h : valid D l m = true) : tidy l m = true ∧ Bound D l m := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨t,u⟩,v⟩,w⟩ := h
  obtain ⟨nd,f⟩ := tidy_ok t
  obtain ⟨q,y,_⟩ := (sees_iff t _).mp u
  exact ⟨t,nd,f,⟨q,y⟩,v,fun eq r => w eq ((sees_vary t).mpr r)⟩

def bit (D : Int) (l : Cloud n) (m : Nat) (k : Int) (q : P) : Bool :=
  decide ((m : Int)+k < D) || (decide ((m : Int)+k=D) && sees l m (exp q))

theorem bit_ok (t : tidy l m = true) :
    bit D l m k p = true ↔ answer D l m k p := by
  simp only [bit,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,sees_vary t,answer]

def anyBit (f : P → Bool) := f .z || f .a || f .b

def getLine (f : P → Bool) : Option P :=
  if !f .z then some .z else if !f .a then some .a else if !f .b then some .b else none

def lookup (D : Int) (l : Cloud n) (m : Nat) : Kind :=
  if (m : Int)+3=D then .three
  else if anyBit (bit D l m 2) then .two (getLine (bit D l m 2))
  else if anyBit (bit D l m 1) then .one (getLine (bit D l m 1))
  else if bit D l m 0 .z then .zero else .silent

theorem any_ok (t : tidy l m = true) :
    anyBit (bit D l m k) = true ↔ ∃ p, answer D l m k p := by
  simp only [anyBit,Bool.or_eq_true,bit_ok t]
  constructor
  · rintro ((w|w)|w)
    · exact ⟨.z,w⟩
    · exact ⟨.a,w⟩
    · exact ⟨.b,w⟩
  rintro ⟨(_|_|_),w⟩
  · exact Or.inl (Or.inl w)
  · exact Or.inl (Or.inr w)
  exact Or.inr w

theorem line_ok (t : tidy l m = true) :
    getLine (bit D l m k) = readLine (answer D l m k) := by
  classical
  have e (v : Bool) : (!v) = true ↔ ¬ v = true := by cases v <;> decide
  have r (q : P) : (!bit D l m k q) = true ↔ ¬ answer D l m k q :=
    (e _).trans (not_congr (bit_ok t))
  unfold getLine readLine
  refine ite_congr (propext (r .z)) (fun _ => rfl) fun _ => ?_
  refine ite_congr (propext (r .a)) (fun _ => rfl) fun _ => ?_
  exact ite_congr (propext (r .b)) (fun _ => rfl) (fun _ => rfl)

theorem lookup_ok {allow : (Points n → Q) → Prop} (s : StarDots allow)
    (h : valid D l m = true) :
    Law (data D l allow) ∧ kind (data D l allow) = lookup D l m := by
  obtain ⟨t,v⟩ := valid_ok h
  refine ⟨lawful s v,?_⟩
  rw [kind,from_top s v]
  unfold decode lookup
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  refine ite_congr (propext (any_ok t).symm) (fun _ => ?_) fun _ => ?_
  · exact congrArg Kind.two (line_ok t).symm
  refine ite_congr (propext (any_ok t).symm) (fun _ => ?_) fun _ => ?_
  · exact congrArg Kind.one (line_ok t).symm
  exact ite_congr (propext (bit_ok t).symm) (fun _ => rfl) (fun _ => rfl)

end Xinghan.Marked.Contact

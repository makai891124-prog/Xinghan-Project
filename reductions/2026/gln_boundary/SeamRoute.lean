import SeamRung
import SeamBound

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

/-! A closed walk in the nonzero field elements. Its increments are the
colours on a polygonal face. No regularity of an exterior graph is used. -/

variable {n : ℕ} {K : Type} [Field K]

def tuck (x : Word n) (a : D) : Word (n+1) := Fin.snoc x a
def front (x : Word (n+1)) : Word n := Fin.init x
def endCol (x : Word (n+1)) : D := x (Fin.last n)

@[simp] lemma front_tuck (x : Word n) (a : D) : front (tuck x a) = x :=
  Fin.init_snoc _ _
@[simp] lemma end_tuck (x : Word n) (a : D) : endCol (tuck x a) = a :=
  by simp [endCol,tuck]
@[simp] lemma tuck_back (x : Word (n+1)) : tuck (front x) (endCol x) = x :=
  Fin.snoc_init_self _
@[simp] lemma list_push (a : D) (x : Word n) :
    List.ofFn (push a x) = a :: List.ofFn x := List.ofFn_cons a x
@[simp] lemma list_tuck (x : Word n) (a : D) :
    List.ofFn (tuck x a) = List.ofFn x ++ [a] := by
  rw [List.ofFn_succ']
  simp [tuck,List.concat_eq_append,Fin.snoc_castSucc,Fin.snoc_last]

def spin (n : ℕ) : Word (n+1) ≃ Word (n+1) where
  toFun x := tuck (drop x) (x 0)
  invFun x := push (endCol x) (front x)
  left_inv x := by simp
  right_inv x := by simp

@[simp] lemma spin_push (a : D) (x : Word n) :
    spin n (push a x) = tuck x a := by simp [spin]
@[simp] lemma spin_back (a : D) (x : Word n) :
    (spin n).symm (tuck x a) = push a x := by simp [spin]

lemma cost_spin (d : Word (n+1)) : cost (spin n d) = cost d := by
  apply word_cases (P := fun d => cost (spin n d) = cost d) _ d
  intro a e
  rw [spin_push,cost_push]
  simp only [cost,Fin.sum_univ_castSucc,tuck,Fin.snoc_castSucc,Fin.snoc_last,add_comm]

lemma list_as_word {l : List D} (h : l.length = n) : ∃ x : Word n, List.ofFn x = l := by
  subst n
  exact ⟨l.get,List.ofFn_get _⟩

open Classical in
def readList (f : Table K n) (l : List D) : K :=
  if h : l.length = n then f (Classical.choose (list_as_word h)) else 0

@[simp] lemma read_ofFn (f : Table K n) (x : Word n) : readList f (List.ofFn x) = f x := by
  unfold readList
  have h : (List.ofFn x).length = n := List.length_ofFn
  rw [dite_eq_left h,List.ofFn_injective (Classical.choose_spec (list_as_word h))]

def rotated (f : Table K (n+1)) (x : Word (n+1)) := f ((spin n).symm x)

lemma read_move (f : Table K (n+1)) (a : D) (l : List D) :
    readList f (a::l) = readList (rotated f) (l++[a]) := by
  by_cases hl : l.length = n
  · obtain ⟨x,rfl⟩ := list_as_word hl
    rw [← list_push,← list_tuck,read_ofFn,read_ofFn,rotated,spin_back]
  · simp [readList,hl]

namespace Palette
variable (p : Palette K)

def route : K → List D → K → Prop
  | s, [], t => s ≠ 0 ∧ s = t
  | s, a::l, t => s ≠ 0 ∧ route (s+p.c a) l t

def Face (x : Word n) : Prop := ∃ s, p.route s (List.ofFn x) s

def OnFace (f : Table K n) : Prop := ∀ x, f x ≠ 0 → p.Face x

lemma route_finish {s t : K} {l : List D} (h : p.route s l t) (a : D) (he : t+p.c a ≠ 0) :
    p.route s (l++[a]) (t+p.c a) := by
  induction l generalizing s with
  | nil =>
    rw [route] at h
    simp only [List.nil_append,route]
    exact ⟨h.1, h.2.symm ▸ he, congrArg (· + p.c a) h.2⟩
  | cons i l ih =>
    rw [route] at h
    rw [List.cons_append,route]
    exact ⟨h.1,ih h.2⟩

lemma route_sum {s t : K} {x : Word n} (h : p.route s (List.ofFn x) t) :
    s + p.charge x = t := by
  induction n generalizing s with
  | zero =>
    simp only [List.ofFn_zero,route] at h
    simpa [charge] using h.2
  | succ n ih =>
    rw [← recover x, list_push,route] at h
    rw [← recover x,charge_push,← add_assoc]
    exact ih h.2

lemma face_balanced {x : Word n} (h : p.Face x) : p.charge x = 0 := by
  obtain ⟨s,hs⟩ := h
  exact add_left_cancel ((p.route_sum hs).trans (add_zero s).symm)

lemma face_spin {x : Word (n+1)} (h : p.Face x) : p.Face (spin n x) := by
  obtain ⟨s,hs⟩ := h
  rw [← recover x,list_push,route] at hs
  rw [← recover x,spin_push,Face,list_tuck]
  exact ⟨s + p.c (x 0), p.route_finish hs.2 _ (by cases h : List.ofFn (drop x) <;> rw [h,route] at hs <;> exact hs.2.1)⟩

lemma face_merge {x : Word n} {a b c : D}
    (h : p.Face (push a (push b x))) (e : p.c a + p.c b = p.c c) :
    p.Face (push c x) := by
  obtain ⟨s,hs⟩ := h
  rw [list_push,list_push,route,route,add_assoc,e] at hs
  exact ⟨s, by rw [list_push,route]; exact ⟨hs.1,hs.2.2⟩⟩

lemma avoid_aba {a b : D} (e : a ≠ b) (l : List D) (s t : K) :
    ¬p.route s (a::b::a::l) t := by
  intro h
  have nz (u : K) (r : List D) (hr : p.route u r t) : u ≠ 0 := by
    cases r <;> rw [route] at hr <;> exact hr.1
  rw [route,route,route] at h
  obtain ⟨i,hi⟩ := p.onto s h.1
  obtain ⟨v,hv⟩ := p.onto _ h.2.2.1
  have hw : p.wires a b i v := by
    rw [wires,hi,hv,add_comm (p.c a),add_comm (p.c b),add_assoc,
      p.twice,add_zero]
    exact ⟨rfl,h.2.1⟩
  have he := (((p.wires_iff _ _ _ _).mp hw).resolve_left (fun h0 => e h0.1)).2.1
  have hn := nz _ _ h.2.2.2
  apply hn
  rw [← hi,he,add_assoc (p.c b) (p.c a) (p.c b),add_comm (p.c a)]
  rw [← add_assoc,p.twice,zero_add,p.twice]

lemma mark_spin (d x : Word (n+1)) : p.mark (spin n d) (spin n x) = p.mark d x := by
  rw [← recover d,← recover x,spin_push,spin_push,p.mark_push]
  simp only [mark,tuck,Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,mul_comm]

lemma rotate_face {f : Table K (n+1)} (hf : p.OnFace f) : p.OnFace (rotated f) := by
  intro x hx
  simpa using p.face_spin (hf _ (show f ((spin n).symm x) ≠ 0 from hx))

lemma rotate_moment (f : Table K (n+1)) (d : Word (n+1)) :
    p.moment (rotated f) (spin n d) = p.moment f d := by
  rw [moment,← Equiv.sum_comp (spin n)]
  simp only [rotated,Equiv.symm_apply_apply,p.mark_spin,moment]

end Palette
end Xinghan.Boundary

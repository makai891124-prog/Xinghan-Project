import FifteenRim

/-!
固定在相同坐标中的两个过去。相同操作对它们施加同一个乘子。
每个新盘消去时带上自己的变量，其他乘子包括所有将来的横档和点。
这里允许所有二元斜率的一次式，实际可在平面中画出的共同操作只占其一部分。
-/

namespace Xinghan.Marked
open Q

variable {n d : Nat} {l : Cloud n} {allow : (Points n → Q) → Prop}
variable {w v : Points n → Q}

def response (w f : Points n → Q) := echo (collectQ fun x => w x * f x)

def sameDots (w v : Points n → Q) (allow : (Points n → Q) → Prop) (d : Nat) :=
  ∀ t : List (Points n → Q), t.length = d → (∀ f ∈ t, allow f) →
    response w (readDots t) = response v (readDots t)

def sameFuture (w v : Points n → Q) (d : Nat) :=
  ∀ (r : Nat) (s t : List (Points (n+r) → Q)),
    s.length + t.length = d+2*r →
    (∀ f ∈ s, Pay (n+r) 1 f) → (∀ f ∈ t, Pay (n+r) 1 f) →
    response w (closeCups n r (readDots (s++t))) =
    response v (closeCups n r (readDots (s++t)))

theorem sum_zero_same (x y : Q) : x+y = 0 ↔ x = y := by
  constructor
  · intro h
    have e := congrArg (fun t => t+y) h
    simpa only [assocQ,doubleQ,zero_add,add0] using e
  rintro rfl
  exact doubleQ _

theorem difference_read (e : ∀ x, cloudAt l x = w x + v x) (f : Points n → Q) :
    echo (sense l f) = 0 ↔ response w f = response v f := by
  simp only [response,sense,e,spread,collect_add,echo_add,sum_zero_same]

theorem same_dots_iff (a : Actual allow) (r : reducedRows l)
    (e : ∀ x, cloudAt l x = w x + v x) :
    sameDots w v allow d ↔ hiddenAt l d := by
  rw [hidden_iff a r]
  constructor
  · rintro h ⟨t,b,g,u⟩
    exact one_nz (u.symm.trans ((difference_read e _).mpr (h t b g)))
  intro h t b g
  apply (difference_read e _).mp
  rcases echo_bit (sense l (readDots t)) with u|u
  · exact u
  exact False.elim (h ⟨t,b,g,u⟩)

theorem future_of_hidden (e : ∀ x, cloudAt l x = w x + v x) (h : hiddenAt l d) :
    sameFuture w v d := by
  intro r s t eq hs ht
  apply (difference_read e _).mp
  apply hidden_pay h
  apply cups_pay
  have k : (s++t).length = d+2*r := by rw [List.length_append,eq]
  rw [← k]
  apply pay_inputs
  intro f m
  exact (List.mem_append.mp m).elim (hs f) (ht f)

theorem future_now (a : Actual allow) (h : sameFuture w v d) :
    sameDots w v allow d := by
  intro t size terms
  exact h 0 [] t (by simp [size]) (by simp) (fun f m => a.affine _ (terms f m))

theorem future_iff (a : Actual allow) (r : reducedRows l)
    (e : ∀ x, cloudAt l x = w x + v x) :
    sameFuture w v d ↔ sameDots w v allow d :=
  ⟨future_now a,fun h => future_of_hidden e ((same_dots_iff a r e).mp h)⟩

theorem future_countertest (a : Actual allow) (r : reducedRows l)
    (e : ∀ x, cloudAt l x = w x + v x) (h : ¬ sameFuture w v d) :
    ∃ t : List (Points n → Q), t.length = d ∧ (∀ f ∈ t, allow f) ∧
      response w (readDots t) ≠ response v (readDots t) := by
  have b : ¬ hiddenAt l d := fun z => h (future_of_hidden e z)
  obtain ⟨t,size,u,z⟩ := Classical.byContradiction (fun q => b ((hidden_iff a r).mpr q))
  refine ⟨t,size,u,?_⟩
  intro eq
  exact one_nz (z.symm.trans ((difference_read e _).mpr eq))

end Xinghan.Marked

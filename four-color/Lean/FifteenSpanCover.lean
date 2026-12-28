import FifteenSpanGraph

/-!
三个实列若要覆盖所有行，九宫格上必须恰好齐成一行或一列。必要性只用三元素划分，先看空类，再看单元素类。
-/
namespace Xinghan.Marked.Contact.Span
open Q

def apart (u : Star P) := distinct u.1 u.2.1 u.2.2
def flat (u : Star P) := u.1 = u.2.1 ∧ u.2.1 = u.2.2
def lines (u v : Star P) := (apart u ∧ flat v) ∨ (flat u ∧ apart v)
def spot (u : Star P) (i : P) : Star Bool :=
  (decide (u.1=i),decide (u.2.1=i),decide (u.2.2=i))

inductive Only : Star Bool → Prop where
  | a : Only (true,false,false)
  | b : Only (false,true,false)
  | c : Only (false,false,true)

theorem missed {u : Star P} (h : ¬apart u) : ∃ i, spot u i=(false,false,false) := by
  obtain ⟨x,y,z₀⟩ := u
  cases x <;> cases y <;> cases z₀ <;>
    first | exact (h (by unfold apart distinct; decide)).elim |
      exact ⟨.z,by decide⟩ | exact ⟨.a,by decide⟩ | exact ⟨.b,by decide⟩

theorem present {u : Star P} (h : apart u) {t : Star Bool} (p : Only t) :
    ∃ i, spot u i=t := by
  obtain ⟨x,y,z₀⟩ := u
  obtain ⟨ha,hb,c⟩ := h
  simp only at ha hb c
  cases p
  · exact ⟨x,by simp [spot,ha.symm,c]⟩
  · exact ⟨y,by simp [spot,ha,hb.symm]⟩
  exact ⟨z₀,by simp [spot,c.symm,hb]⟩

theorem lonely {u : Star P} (h : ¬flat u) : ∃ i, Only (spot u i) := by
  obtain ⟨x,y,z₀⟩ := u
  by_cases ha : x=y
  · subst y
    have hb : x≠z₀ := fun f => h ⟨rfl,f⟩
    exact ⟨z₀,by simp only [spot,decide_eq_false hb];exact Only.c⟩
  by_cases c : x=z₀
  · subst z₀
    exact ⟨y,by simp only [spot,decide_eq_false ha];exact Only.b⟩
  exact ⟨x,by simp only [spot,decide_eq_false (Ne.symm ha),decide_eq_false (Ne.symm c)];exact Only.a⟩

theorem shape {u v : Star P} (no : ∀ i j₀, spot u i ≠ spot v j₀) : lines u v := by
  by_cases d : apart u
  · apply Or.inl
    refine ⟨d,Classical.byContradiction fun h => ?_⟩
    obtain ⟨i,hb⟩ := lonely h
    obtain ⟨k,e⟩ := present d hb
    exact no k i e
  have dv : apart v := by
    apply Classical.byContradiction
    intro h
    obtain ⟨ha,i⟩ := missed d
    obtain ⟨hb,k⟩ := missed h
    exact no ha hb (i.trans k.symm)
  apply Or.inr
  refine ⟨Classical.byContradiction fun h => ?_,dv⟩
  obtain ⟨i,hb⟩ := lonely h
  obtain ⟨k,e⟩ := present dv hb
  exact no i k e.symm

def rowVal (i : P) := exp (.a + -i)
def tag (i k : P) : Bool := decide (i=k)
def diag (x y : P) : Pair := (exp x, exp y)
def tile (i k : P) : Pair := (rowVal i, rowVal k)

theorem singular (i x : P) :
    decide (echo (α₂*(rowVal i * exp x))=1) = !(tag x i) := by
  cases i <;> cases x <;> decide

theorem grid (i k x y : P) :
    j (tile i k) (diag x y) = (tag x i ^^ tag y k) := by
  have h (u v : Bool) : ((!u) ^^ (!v)) = (u ^^ v) := by cases u <;> cases v <;> rfl
  unfold j tile diag
  dsimp only
  rw [tr_bit,singular,singular,h]

def bitAt (u v : Star P) (i k : P) : Star Bool :=
  (j (tile i k) (diag u.1 v.1),j (tile i k) (diag u.2.1 v.2.1),
    j (tile i k) (diag u.2.2 v.2.2))

theorem zero_iff (u v : Star P) (i k : P) :
    bitAt u v i k=(false,false,false) ↔ spot u i = spot v k := by
  simp [bitAt,spot,grid,tag]

theorem singleton_at {u : Star P} (h : apart u) (i : P) : Only (spot u i) := by
  obtain ⟨x,y,z₀⟩ := u
  cases x <;> cases y <;> cases z₀ <;> simp [apart,distinct] at h <;>
    (cases i <;> first | exact Only.a | exact Only.b | exact Only.c)

def contrast (x : Star Bool) := uneven x.1 x.2.1 x.2.2

theorem useful {u v : Star P} (h : lines u v) (i k : P) : contrast (bitAt u v i k) := by
  have flat_eq {l : Star P} (p : flat l) (t : P) : ∃ d : Bool, spot l t=(d,d,d) := by
    obtain ⟨x,y,z₀⟩ := l
    obtain ⟨e,f⟩ := p
    simp only at e f
    subst z₀ y
    exact ⟨_,rfl⟩
  let op : Star Bool → Star Bool → Star Bool :=
    fun x y => (x.1 ^^ y.1,x.2.1 ^^ y.2.1,x.2.2 ^^ y.2.2)
  rw [show bitAt u v i k = op (spot u i) (spot v k) by simp only [op,bitAt,grid,spot,tag]]
  have nz {t : Star Bool} (g : Only t) (d : Bool) :
      contrast (op t (d,d,d)) ∧ contrast (op (d,d,d) t) := by
    unfold contrast uneven
    cases g <;> cases d <;> decide
  rcases h with ⟨m,p⟩|⟨p,m⟩
  · obtain ⟨d,f⟩ := flat_eq p k
    rw [f]
    exact (nz (singleton_at m i) d).1
  obtain ⟨d,f⟩ := flat_eq p i
  rw [f]
  exact (nz (singleton_at m k) d).2

theorem six_lines (u v : Star P) :
    (∀ i k, bitAt u v i k ≠ (false,false,false)) ↔ lines u v := by
  constructor
  · exact fun h => shape (fun i k e => h i k ((zero_iff _ _ _ _).mpr e))
  intro h i k f
  have d := useful h i k
  rw [f] at d
  exact d ⟨rfl,rfl⟩

variable {n : Nat}

theorem exact_tiles (w : Word n) (i k : P) : ∃ e : Edge n, cast w e=tile i k := by
  obtain ⟨e,h⟩ := full (rowVal i) (rowVal k) (exp_nz _) (exp_nz _)
  exact ⟨.central e,h⟩

theorem each_code (w : Word n) (e : Edge n) : ∃ i k, cast w e=diag i k :=
  ⟨phase (cast w e).1,phase (cast w e).2,by
    simp [diag, read_phase (cast_live w e).1,read_phase (cast_live w e).2]⟩

theorem as_tile (w : Word n) (e : Edge n) : ∃ i k, cast w e=tile i k := by
  have key (i : P) : rowVal (.a + -i)=exp i := by cases i <;> rfl
  obtain ⟨i,k,h⟩ := each_code w e
  exact ⟨.a+ -i,.a+ -k,by rw [h,tile,key,key];rfl⟩

def no_hole (w : Word n) (a b c : Edge n) :=
  ∀ e, (table w e a,table w e b,table w e c) ≠ (false,false,false)

theorem common_light {w : Word n} {a b c : Edge n} {u v : Star P}
    (x : cast w a=diag u.1 v.1) (y : cast w b=diag u.2.1 v.2.1)
    (z : cast w c=diag u.2.2 v.2.2) :
    (no_hole w a b c ↔ lines u v) ∧ (lines u v → ok3 (table w) a b c) := by
  have s (h : lines u v) : ok3 (table w) a b c := by
    intro e
    obtain ⟨i,k,f⟩ := as_tile w e
    simp only [table,x,y,z,f]
    exact useful h i k
  refine ⟨⟨fun g => (six_lines _ _).mp ?_,?_⟩,s⟩
  · intro i k
    obtain ⟨e,f⟩ := exact_tiles w i k
    have l := g e
    simp only [table,x,y,z,f] at l
    exact l
  intro h e bad
  have t := s h e
  simp only [Prod.mk.injEq] at bad
  exact t ⟨bad.1.trans bad.2.1.symm,bad.2.1.trans bad.2.2.symm⟩

theorem columns_work {w : Word n} {a b c : Edge n} (h : no_hole w a b c) :
    Proper (net n) (ink3 (table w) a b c) := by
  obtain ⟨i,j₁,x⟩ := each_code w a
  obtain ⟨k,l,y⟩ := each_code w b
  obtain ⟨m,r,z⟩ := each_code w c
  have t := common_light (u:=(i,k,m)) (v:=(j₁,l,r)) x y z
  exact read3 (all_parity w) (t.2 (t.1.mp h))

theorem core_present (n : Nat) (a : Core) : occurs (net n) (.central a) := by
  have u : ∀ e : Core, ∃ t ∈ base23, t.1=e ∨ t.2.1=e ∨ t.2.2=e := by decide
  obtain ⟨s,h,q⟩ := u a
  refine ⟨onStar Edge.central s,List.mem_append_left _ (List.mem_map.mpr
    ⟨s,List.mem_append_left _ h,rfl⟩),?_⟩
  simp only [onStar,Edge.central.injEq];exact q

theorem missing_row {w : Word n} {a b c : Edge n} {f : Bool → Bool → Bool → P}
    (h : Proper (net n) (fun e => f (table w e a) (table w e b) (table w e c))) :
    no_hole w a b c := by
  intro e dark
  obtain ⟨i,k,g⟩ := as_tile w e
  obtain ⟨t,u⟩ := full (rowVal i) (rowVal k) (exp_nz _) (exp_nz _)
  have r (l : Edge n) : table w (.central t) l=table w e l := by
    change j (core t) _ = j (cast w e) _
    rw [u,g]; rfl
  rw [← r,← r,← r] at dark
  simp only [Prod.mk.injEq] at dark
  obtain ⟨x,y,z⟩ := dark
  obtain ⟨⟨l,m,p⟩,q,d⟩ := core_present n t
  have law := all_parity w _ q
  obtain ⟨a₀,b₀,c₀⟩ := (sum_zero_iff _ _ _).mp (h _ q)
  simp only at law d a₀ b₀ c₀
  rcases d with rfl|rfl|rfl
  · exact b₀ (by simp [law,x,y,z])
  · exact c₀ (by simp [law,x,y,z])
  have pa := law a
  have pb := law b
  have pc := law c
  rw [x] at pa
  rw [y] at pb
  rw [z] at pc
  have eq (d t₀ : Bool) (k₀ : false=(d ^^ t₀)) : d=t₀ := by
    cases d <;> cases t₀ <;> first | rfl | contradiction
  apply a₀
  rw [eq _ _ pa,eq _ _ pb,eq _ _ pc]

theorem cover_iff (w : Word n) (a b c : Edge n) : no_hole w a b c ↔
    ∃ f : Bool → Bool → Bool → P,
      Proper (net n) (fun e => f (table w e a) (table w e b) (table w e c)) :=
  ⟨fun h => ⟨fun u v t => phase (shade u v t),columns_work h⟩,
    fun ⟨_,h⟩ => missing_row h⟩

end Xinghan.Marked.Contact.Span

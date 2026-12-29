import Std

/-! Greedy avoidance of -2a + 2b + 2c on consecutive triples.
    The predicate is defined by scanning the positive integers in order. -/

namespace GreedyFibonacci

def Next (S : Nat → Prop) (a b : Nat) : Prop :=
  S a ∧ S b ∧ a < b ∧ ∀ i, a < i → i < b → ¬ S i

def Blocked (S : Nat → Prop) (x : Nat) : Prop :=
  ∃ a b c, Next S a b ∧ Next S b c ∧ x + 2*a = 2*b + 2*c

theorem local_block {S T : Nat → Prop} {x : Nat}
    (h : ∀ i < x, S i ↔ T i) (p : Blocked S x) : Blocked T x := by
  obtain ⟨a,b,c,⟨sa,sb,ab,g⟩,⟨_,sc,bc,f⟩,e⟩ := p
  exact ⟨a,b,c,⟨(h a (by omega)).mp sa,(h b (by omega)).mp sb,ab,
      fun i l r v => g i l r ((h i (by omega)).mpr v)⟩,
    ⟨(h b (by omega)).mp sb,(h c (by omega)).mp sc,bc,
      fun i l r v => f i l r ((h i (by omega)).mpr v)⟩,e⟩

def chosen (x : Nat) : Prop :=
  0 < x ∧ ¬ Blocked (fun i => ∃ _h : i < x, chosen i) x
termination_by x
decreasing_by assumption

theorem rule (x : Nat) : chosen x ↔ 0 < x ∧ ¬ Blocked chosen x := by
  have e : Blocked (fun i => ∃ _h : i < x, chosen i) x ↔ Blocked chosen x :=
    ⟨local_block (fun _ h => ⟨fun p => p.choose_spec,fun v => ⟨h,v⟩⟩),
     local_block (fun _ h => ⟨fun v => ⟨h,v⟩,fun p => p.choose_spec⟩)⟩
  conv => lhs; rw [chosen]
  rw [e]

theorem avoids (x : Nat) (hx : chosen x) : ¬ Blocked chosen x := ((rule x).mp hx).2

/-- No legal competitor can include the first positive number skipped by us
    while agreeing at every earlier position. -/
theorem earliest (T : Nat → Prop) (legal : ∀ y, T y → ¬ Blocked T y)
    (x : Nat) (pos : 0 < x) (same : ∀ i < x, chosen i ↔ T i) (hit : T x) :
    chosen x :=
  (rule x).mpr ⟨pos,fun p => legal x hit (local_block same p)⟩

theorem odd (j : Nat) : chosen (2*j+1) := by
  refine (rule _).mpr ⟨by omega,?_⟩
  rintro ⟨a,b,c,_,_,e⟩
  omega

theorem small {x : Nat} (h : 0 < x) (u : x < 8) : chosen x := by
  refine (rule _).mpr ⟨h,?_⟩
  rintro ⟨a,b,c,⟨sa,_,ab,_⟩,⟨_,_,bc,_⟩,e⟩
  have := ((rule a).mp sa).1
  omega

theorem gap {a b : Nat} (p : Next chosen a b) :
    b = a+1 ∨ (b = a+2 ∧ ¬chosen (a+1)) := by
  obtain ⟨_,_,ab,g⟩ := p
  by_cases h : b = a+1
  · exact .inl h
  have n := g (a+1) (by omega) (by omega)
  have bound : b ≤ a+2 := by
    apply Classical.byContradiction
    intro ne
    exact g (2*((a+1)/2)+1) (by omega) (by omega) (odd _)
  exact .inr ⟨by omega,n⟩

theorem prev {b c : Nat} (hc : chosen c) :
    Next chosen b c ↔
      (c=b+1 ∧ chosen b) ∨ (c=b+2 ∧ ¬chosen (b+1) ∧ chosen b) := by
  constructor
  · intro h
    rcases gap h with h1|⟨h1,h2⟩
    · exact .inl ⟨h1,h.1⟩
    · exact .inr ⟨h1,h2,h.1⟩
  · rintro (⟨e,p⟩|⟨e,q,p⟩)
    · exact ⟨p,hc,by omega,by intros; omega⟩
    · refine ⟨p,hc,by omega,?_⟩
      intro i l r
      rw [show i=b+1 by omega]
      exact q

def Finish (c d : Nat) : Prop :=
  ∃ a b, Next chosen a b ∧ Next chosen b c ∧ b=a+d

theorem finish_rule (c d : Nat) (hc : 4 ≤ c) (hd : d = 1 ∨ d = 2) :
    Finish c d ↔ chosen c ∧
      ((chosen (c-1) ∧ chosen (c-1-d) ∧ (d = 2 → ¬chosen (c-2))) ∨
       (¬chosen (c-1) ∧ chosen (c-2) ∧ chosen (c-2-d) ∧ (d = 2 → ¬chosen (c-3)))) := by
  constructor
  · rintro ⟨a,b,p,q,e⟩
    refine ⟨q.2.1,?_⟩
    rcases gap q with h|⟨h,m⟩
    · left
      rw [show c-1=b by omega,show b-d=a by omega]
      refine ⟨q.1,p.1,?_⟩
      intro d2
      exact p.2.2.2 _ (by omega) (by omega)
    · right
      rw [show c-1=b+1 by omega,show c-2=b by omega,show b-d=a by omega]
      refine ⟨m,q.1,p.1,?_⟩
      intro d2
      exact p.2.2.2 _ (by omega) (by omega)
  · rintro ⟨hit,⟨p,u,v⟩|⟨m,p,u,v⟩⟩
    · refine ⟨c-1-d,c-1,(prev p).mpr ?_,(prev hit).mpr (.inl ⟨by omega,p⟩),by omega⟩
      rcases hd with e|e
      · exact .inl ⟨by omega,u⟩
      · exact .inr ⟨by omega,by rw [show c-1-d+1=c-2 by omega]; exact v e,u⟩
    · refine ⟨c-2-d,c-2,(prev p).mpr ?_,(prev hit).mpr (.inr ⟨by omega,?_,p⟩),by omega⟩
      · rcases hd with e|e
        · exact .inl ⟨by omega,u⟩
        · exact .inr ⟨by omega,by rw [show c-2-d+1=c-3 by omega]; exact v e,u⟩
      · rw [show c-2+1=c-1 by omega]
        exact m

theorem split_block (s : Nat) (h : 2 ≤ s) :
    Blocked chosen (2*s) ↔ Finish (s-1) 1 ∨ Finish (s-2) 2 := by
  constructor
  · rintro ⟨a,b,c,p,q,e⟩
    rcases gap p with u|⟨u,_⟩
    · left; rw [show s-1=c by omega]; exact ⟨a,b,p,q,u⟩
    · right; rw [show s-2=c by omega]; exact ⟨a,b,p,q,u⟩
  · rintro (⟨a,b,p,q,e⟩|⟨a,b,p,q,e⟩)
    · exact ⟨a,b,s-1,p,q,by omega⟩
    · exact ⟨a,b,s-2,p,q,by omega⟩


open Classical in
noncomputable def bit (i : Nat) : Bool := decide (chosen (2*i))

@[simp] theorem bit_true (i : Nat) : bit i = true ↔ chosen (2*i) := by
  classical
  unfold bit
  exact decide_eq_true_iff

def leftBit (x y : Bool) := !(x || y)
def rightBit (x y z : Bool) := (x || y) && !(y && z)

theorem even_bit (j : Nat) (hj : 3 ≤ j) :
    bit (2*j) = leftBit (bit (j-2)) (bit (j-1)) := by
  apply Bool.eq_iff_iff.mpr
  rw [bit_true,rule,split_block _ (by omega),finish_rule _ 1 (by omega) (by omega),
      finish_rule _ 2 (by omega) (by omega)]
  simp only [show 2*j-1 = 2*(j-1)+1 by omega, show 2*j-2 = 2*(j-1) by omega,
    show 2*(j-1)+1-1 = 2*(j-1) by omega, show 2*(j-1)+1-2 = 2*(j-2)+1 by omega,
    show 2*(j-1)+1-3 = 2*(j-2) by omega, show 2*(j-1)-1 = 2*(j-2)+1 by omega,
    show 2*(j-1)-2 = 2*(j-2) by omega, show 2*(j-2)+1-1 = 2*(j-2) by omega,
    odd, leftBit,Bool.not_eq_true',Bool.or_eq_false_iff,Bool.eq_false_iff,bit_true]
  have h : 0 < 2*(2*j) := by omega
  have no : 1 ≠ (2:Nat) := by decide
  have o : chosen (2*(j-2)-1) := by rw [show 2*(j-2)-1=2*(j-3)+1 by omega]; exact odd _
  by_cases a : chosen (2*(j-2)) <;> by_cases b : chosen (2*(j-1)) <;>
    simp [no,h,a,b,o,bit_true]

theorem odd_bit (j : Nat) (hj : 3 ≤ j) :
    bit (2*j+1) = rightBit (bit (j-2)) (bit (j-1)) (bit j) := by
  apply Bool.eq_iff_iff.mpr
  rw [bit_true,rule,split_block _ (by omega),finish_rule _ 1 (by omega) (by omega),
      finish_rule _ 2 (by omega) (by omega)]
  simp only [show 2*j+1-1 = 2*j by omega, show 2*j+1-2 = 2*(j-1)+1 by omega,
    show 2*j-1 = 2*(j-1)+1 by omega, show 2*j-2 = 2*(j-1) by omega,
    show 2*(j-1)+1-1 = 2*(j-1) by omega, show 2*(j-1)+1-2 = 2*(j-2)+1 by omega,
    show 2*(j-1)+1-3 = 2*(j-2) by omega, show 2*(j-1)-1 = 2*(j-2)+1 by omega,
    show 2*(j-1)-2 = 2*(j-2) by omega, show 2*(j-2)+1-1 = 2*(j-2) by omega,
    odd, rightBit,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,bit_true]
  have h : 0 < 2*(2*j+1) := by omega
  have no : 1 ≠ (2:Nat) := by decide
  have o : chosen (2*(j-2)-1) := by rw [show 2*(j-2)-1=2*(j-3)+1 by omega]; exact odd _
  by_cases a : chosen (2*(j-2)) <;> by_cases b : chosen (2*(j-1)) <;>
    simp [no,h,a,b,o,bit_true]

theorem first_bits :
    bit 1 = true ∧ bit 2 = true ∧ bit 3 = true ∧ bit 4 = false ∧ bit 5 = false := by
  have adj (j : Nat) (hj : 1 ≤ j) (hu : j ≤ 6) : Next chosen j (j+1) :=
    ⟨small hj (by omega),small (by omega) (by omega),by omega,by intros;omega⟩
  simp [Bool.eq_false_iff, bit_true]
  exact ⟨small (by decide) (by decide),small (by decide) (by decide),
    small (by decide) (by decide),
    fun h => avoids _ h ⟨1,2,3,adj 1 (by decide) (by decide),adj 2 (by decide) (by decide),rfl⟩,
    fun h => avoids _ h ⟨2,3,4,adj 2 (by decide) (by decide),adj 3 (by decide) (by decide),rfl⟩⟩

theorem paired (j : Nat) (hj : 2 ≤ j) :
    bit (2*j) = leftBit (bit (j-2)) (bit (j-1)) ∧
    bit (2*j+1) = rightBit (bit (j-2)) (bit (j-1)) (bit j) := by
  by_cases h : j = 2
  · subst j
    obtain ⟨a,b,_,c,d⟩ := first_bits
    change bit 4 = leftBit (bit 0) (bit 1) ∧ bit 5 = rightBit (bit 0) (bit 1) (bit 2)
    rw [a,b,c,d]; cases bit 0 <;> decide
  exact ⟨even_bit j (by omega),odd_bit j (by omega)⟩


/-! Five bits suffice to determine both child windows. -/
structure Window where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool

noncomputable def state (j : Nat) : Window :=
  ⟨bit (j-4), bit (j-3), bit (j-2), bit (j-1), bit j⟩

def L (s : Window) : Window :=
  ⟨leftBit s.a s.b, rightBit s.a s.b s.c, leftBit s.b s.c,
    rightBit s.b s.c s.d, leftBit s.c s.d⟩

def R (s : Window) : Window :=
  ⟨rightBit s.a s.b s.c, leftBit s.b s.c, rightBit s.b s.c s.d,
    leftBit s.c s.d, rightBit s.c s.d s.e⟩

theorem children (j : Nat) (h : 4 ≤ j) :
    state (2*j) = L (state j) ∧ state (2*j+1) = R (state j) := by
  obtain ⟨a,b⟩ := paired (j-2) (by omega)
  obtain ⟨c,d⟩ := paired (j-1) (by omega)
  obtain ⟨e,f⟩ := paired j (by omega)
  simp only [state, L, R, show 2*j+1-4=2*(j-2)+1 by omega,
    show 2*j+1-3=2*(j-1) by omega,show 2*j+1-2=2*(j-1)+1 by omega,
    show 2*j+1-1=2*j by omega,show 2*j-4=2*(j-2) by omega,
    show 2*j-3=2*(j-2)+1 by omega,show 2*j-2=2*(j-1) by omega,
    show 2*j-1=2*(j-1)+1 by omega,a,b,c,d,e,f,Nat.sub_sub]
  <;> constructor <;> trivial

def val (x : Bool) : Nat := if x then 1 else 0

/-- Deficit on the descendants of one state, starting with the indicator of 11. -/
def mass : Nat → Window → Nat
  | 0, s => val (s.d && s.e)
  | k+1, s => mass k (L s) + mass k (R s)

set_option maxHeartbeats 2000000 in
theorem seed_identity (s : Window) :
    mass 6 s = mass 5 s + mass 4 s := by
  obtain ⟨a,b,c,d,e⟩ := s
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem mass_fib (m : Nat) (s : Window) :
    mass (m+6) s = mass (m+5) s + mass (m+4) s := by
  induction m generalizing s with
  | zero => exact seed_identity s
  | succ m ih =>
    change mass (m+6+1) s = mass (m+5+1) s + mass (m+4+1) s
    rw [mass, ih (L s), ih (R s)]
    change _ = mass (m+5) (L s) + mass (m+5) (R s) +
      (mass (m+4) (L s) + mass (m+4) (R s))
    omega

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1) + fib n

def seeds (m : Nat) :=
  mass m ⟨true,true,false,false,false⟩ + mass m ⟨true,false,false,false,false⟩ +
  mass m ⟨false,false,false,false,false⟩ + mass m ⟨false,false,false,false,true⟩ +
  mass m ⟨false,false,false,true,false⟩ + mass m ⟨false,false,true,false,true⟩

theorem seeds_fib (m : Nat) : seeds m = fib m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 | 1 | 2 | 3 | 4 | 5 => decide
    | i+6 =>
      have p : seeds (i+6) = seeds (i+5) + seeds (i+4) := by
        unfold seeds
        simp only [mass_fib i]
        omega
      rw [p,ih (i+5) (by omega),ih (i+4) (by omega)]
      exact (fib.eq_3 (i+4)).symm

theorem seed_states (m : Nat) :
    mass m (state 6) + mass m (state 7) + mass m (state 8) + mass m (state 9) +
      mass m (state 10) + mass m (state 11) = seeds m := by
  obtain ⟨a,b,c,d,e⟩ := first_bits
  obtain ⟨f,g⟩ := paired 3 (by decide)
  obtain ⟨h,i⟩ := paired 4 (by decide)
  obtain ⟨j,k⟩ := paired 5 (by decide)
  have p6 : bit 6 = false := by simpa [a,b,leftBit] using f
  have p7 : bit 7 = false := by simpa [a,b,c,rightBit] using g
  have p8 : bit 8 = false := by simpa [b,c,leftBit] using h
  have p9 : bit 9 = true := by simpa [b,c,d,rightBit] using i
  have p10 : bit 10 = false := by simpa [c,d,leftBit] using j
  have p11 : bit 11 = true := by simpa [c,d,e,rightBit] using k
  simp [state,b,c,d,e,p6,p7,p8,p9,p10,p11,seeds]


/-! Counting positive terms strictly below x. -/
open Classical in
noncomputable def before : Nat → Nat
  | 0 => 0
  | x+1 => before x + if chosen x then 1 else 0

noncomputable def losses : Nat → Nat
  | 0 => 0
  | x+1 => losses x + if 2 ≤ x then mass 0 (state x) else 0

theorem losses_mono {x y : Nat} (h : x ≤ y) : losses x ≤ losses y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [losses]; omega

theorem before_even (i : Nat) : before (2*i+1) = before (2*i) + val (bit i) := by
  classical
  rw [before]
  simp [val]

theorem before_odd (i : Nat) : before (2*i+2) = before (2*i+1)+1 := by
  rw [before,if_pos (odd _)]

theorem pair_loss (q : Nat) (hq : 2 ≤ q) :
    val (bit (2*q)) + val (bit (2*q+1)) + mass 0 (state q) = 1 := by
  rw [(paired q hq).1,(paired q hq).2]
  simp only [mass,state]
  cases bit (q-2) <;> cases bit (q-1) <;> cases bit q <;> decide

theorem four (q : Nat) (hq : 2 ≤ q) :
    before (4*(q+1)) + mass 0 (state q) = before (4*q) + 3 := by
  have a := before_even (2*q)
  have b := before_odd (2*q)
  have c := before_even (2*q+1)
  have d := before_odd (2*q+1)
  have e := pair_loss q hq
  rw [show 2*(2*q)=4*q by omega] at a b
  rw [show 2*(2*q+1)=4*q+2 by omega] at c d
  rw [show 4*(q+1)=4*q+2+2 by omega]
  omega

theorem first_count : before 8 = 7 := by
  have zero : ¬ chosen 0 := by rw [rule]; omega
  simp [before,zero,small (x:=1) (by decide) (by decide),small (x:=2) (by decide) (by decide),
    small (x:=3) (by decide) (by decide),small (x:=4) (by decide) (by decide),
    small (x:=5) (by decide) (by decide),small (x:=6) (by decide) (by decide),
    small (x:=7) (by decide) (by decide)]

theorem count_loss (q : Nat) (h : 2 ≤ q) :
    before (4*q) + losses q = 3*q + 1 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => change before 8 + losses 2 = 7; rw [first_count]; simp [losses]
  | succ d ih =>
    have a := four (2+d) (by omega)
    change before (4*(2+d+1)) + losses (2+d+1) = 3*(2+d+1)+1
    rw [losses,if_pos (by omega)]
    omega

theorem initial_loss : losses 3 = 1 ∧ losses 6 = 2 := by
  obtain ⟨a,b,c,d,e⟩ := first_bits
  simp [losses,mass,state,a,b,c,d,e,val]

/-- Dyadic interval identity, valid for an arbitrary starting state j ≥ 4. -/
theorem block (m j : Nat) (h : 4 ≤ j) :
    losses ((j+1)*2^m) = losses (j*2^m) + mass m (state j) := by
  induction m generalizing j with
  | zero => simp only [Nat.pow_zero,Nat.mul_one]; rw [losses,if_pos (by omega)]
  | succ m ih =>
    have a := ih (2*j) (by omega)
    have b := ih (2*j+1) (by omega)
    rw [(children j h).1] at a
    rw [(children j h).2] at b
    rw [show (j+1)*2^(m+1)=(2*j+1+1)*2^m by
          rw [Nat.pow_succ,Nat.mul_comm (2^m) 2,← Nat.mul_assoc,show (j+1)*2=2*j+1+1 by omega],
        show j*2^(m+1)=(2*j)*2^m by
          rw [Nat.pow_succ,Nat.mul_comm (2^m) 2,← Nat.mul_assoc,Nat.mul_comm j 2],
        b,a,mass,Nat.add_assoc]

theorem loss_six (m : Nat) : losses (6*2^m) = fib (m+1)+1 := by
  induction m with
  | zero => exact initial_loss.2
  | succ m ih =>
    have a := block m 6 (by decide)
    have b := block m 7 (by decide)
    have c := block m 8 (by decide)
    have d := block m 9 (by decide)
    have e := block m 10 (by decide)
    have f := block m 11 (by decide)
    have g := (seed_states m).trans (seeds_fib m)
    rw [Nat.pow_succ,show 6*(2^m*2) = 12*2^m by omega, fib.eq_3 m]
    rw [show losses (12*2^m) = _ from f,show losses (11*2^m) = _ from e,
      show losses (10*2^m) = _ from d,show losses (9*2^m) = _ from c,
      show losses (8*2^m) = _ from b,show losses (7*2^m) = _ from a,ih]
    omega

theorem loss_three (m : Nat) : losses (3*2^m) = fib m + 1 := by
  cases m with
  | zero => exact initial_loss.1
  | succ m =>
    rw [Nat.pow_succ,show 3*(2^m*2)=6*2^m by omega]
    exact loss_six m

/-- The conjectured count at the OEIS cutoffs. -/
theorem oeis_A403651 (m : Nat) :
    before (12*2^m) + fib m = 9*2^m := by
  have pos : 0 < 2^m := Nat.pow_pos (by decide)
  have h := count_loss (3*2^m) (by omega)
  rw [loss_three,show 4*(3*2^m)=12*2^m by omega] at h
  omega


/-- The book's other family of cutoffs uses the all-alternating window. -/
theorem alternate (m : Nat) :
    mass m ⟨false,true,false,true,false⟩ = 0 ∧
    mass m ⟨true,false,true,false,true⟩ = 0 := by
  induction m with
  | zero => decide
  | succ m ih =>
    change mass m ⟨false,true,false,true,false⟩ + mass m ⟨true,false,true,false,true⟩ = 0 ∧
      mass m ⟨false,true,false,true,false⟩ + mass m ⟨true,false,true,false,true⟩ = 0
    rw [ih.1,ih.2]
    decide

theorem state24 : state 24 = ⟨false,true,false,true,false⟩ := by
  obtain ⟨a,b,c,d,e⟩ := first_bits
  have f : bit 6 = false := by simpa [a,b,leftBit] using (paired 3 (by decide)).1
  change state (2*12) = _
  rw [(children 12 (by decide)).1,show state 12 = L (state 6) from (children 6 (by decide)).1]
  simp [state,b,c,d,e,f,L,leftBit,rightBit]

theorem book_cutoff (m : Nat) :
    before (100*2^m) + fib (m+3) = 75*2^m := by
  have pos : 0 < 2^m := Nat.pow_pos (by decide)
  have h := count_loss (25*2^m) (by omega)
  have p := block m 24 (by decide)
  rw [state24,(alternate m).1,Nat.add_zero] at p
  have a := loss_six (m+2)
  rw [Nat.pow_succ,Nat.pow_succ,show 6*(2^m*2*2) = 24*2^m by omega] at a
  rw [show 4*(25*2^m)=100*2^m by omega,show losses (25*2^m) = _ from p,a] at h
  change before (100*2^m) + (fib (m+3)+1) = 3*(25*2^m)+1 at h
  omega


/-- One uniform bound for all cutoffs, between two neighbouring powers of two. -/
theorem envelope (m x : Nat) (lo : 12*2^m ≤ x) (hi : x < 12*2^(m+1)) :
    4*before x + 4*fib m ≤ 3*x + 2 ∧
    3*x ≤ 4*before x + 4*fib (m+1) + 3 := by
  let q := x / 4
  have h : 4*q ≤ x ∧ x < 4*q+4 := by unfold q; omega
  have pos : 0 < 2^m := Nat.pow_pos (by decide)
  have hq : 3 ≤ q := by omega
  have a := losses_mono (x := 3*2^m) (y := q) (by omega)
  have b := losses_mono (x := q+1) (y := 3*2^(m+1)) (by omega)
  have c := count_loss q (by omega)
  have d := count_loss (q+1) (by omega)
  rw [loss_three] at a b
  rw [show 4*(q+1)=4*q+3+1 by omega,before,if_pos
    (show chosen (4*q+3) by rw [show 4*q+3=2*(2*q+1)+1 by omega]; exact odd _)] at d
  have f := before_even (2*q)
  have g := before_odd (2*q)
  have i := before_even (2*q+1)
  rw [show 2*(2*q)=4*q by omega] at f g
  rw [show 2*(2*q+1)=4*q+2 by omega] at i
  change before (4*q+3) = before (4*q+2) + val (bit (2*q+1)) at i
  have u := pair_loss q (by omega)
  have cases : x=4*q ∨ x=4*q+1 ∨ x=4*q+2 ∨ x=4*q+3 := by omega
  rcases cases with h0|h0|h0|h0 <;> rw [h0] <;> omega

/-- A uniform recurrence for losses along every fixed integer ray from j ≥ 6. -/
theorem ray_loss (m j : Nat) (h : 6 ≤ j) :
    losses (j*2^(m+6)) + 1 = losses (j*2^(m+5)) + losses (j*2^(m+4)) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction r with
  | zero =>
    rw [Nat.add_zero,loss_six,loss_six,loss_six]
    have a : fib (m+7) = fib (m+6) + fib (m+5) := fib.eq_3 (m+5)
    change fib (m+7)+1+1 = fib (m+6)+1+(fib (m+5)+1)
    omega
  | succ r ih =>
    rw [show 6+r.succ=6+r+1 by omega,block _ (6+r) (by omega),
      block (m+5) (6+r) (by omega),block (m+4) (6+r) (by omega),mass_fib m]
    omega



def FibAt (m j : Nat) : Prop :=
  losses (j*2^(m+6)) + 1 = losses (j*2^(m+5)) + losses (j*2^(m+4))

theorem backward (m j : Nat) (hj : 4 ≤ j) (h : FibAt m (j+1)) : FibAt m j := by
  unfold FibAt at *
  rw [block _ j hj,block (m+5) j hj,block (m+4) j hj,mass_fib m] at h
  omega

theorem first_pair (m : Nat) :
    losses (8*2^m) = fib (m+1)+1 +
      mass m ⟨true,true,false,false,false⟩ + mass m ⟨true,false,false,false,false⟩ := by
  have p := block m 6 (by decide)
  have q := block m 7 (by decide)
  rw [show losses (8*2^m) = _ from q,show losses (7*2^m) = _ from p,loss_six]
  obtain ⟨a,b,c,d,e⟩ := first_bits
  have f : bit 6 = false := by simpa [a,b,leftBit] using (paired 3 (by decide)).1
  have g : bit 7 = false := by simpa [a,b,c,rightBit] using (paired 3 (by decide)).2
  simp [state,b,c,d,e,f,g]

theorem ray_one_start : FibAt 0 1 ∧ FibAt 1 1 := by
  have a : losses 16 = 3 := first_pair 1
  have b : losses 32 = 3 := first_pair 2
  have c : losses 64 = 5 := first_pair 3
  have d : losses 128 = 7 := first_pair 4
  change losses 64+1 = losses 32+losses 16 ∧ losses 128+1 = losses 64+losses 32
  omega

theorem halve (m j : Nat) (h : FibAt m (2*j)) : FibAt (m+1) j := by
  have eq (k : Nat) : (2*j)*2^k = j*2^(k+1) := by
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,← Nat.mul_assoc,Nat.mul_comm j 2]
  unfold FibAt at *
  rw [eq,eq,eq] at h
  exact h

theorem all_rays (m j : Nat) (hj : 0 < j) : FibAt m j := by
  have h4 (i) : FibAt i 4 :=
    backward i 4 (by decide) (backward i 5 (by decide) (ray_loss i 6 (by decide)))
  have h2 (i : Nat) : FibAt i 2 := by
    cases i with
    | zero => exact ray_one_start.2
    | succ i => exact halve i 2 (h4 i)
  match j with
  | 0 => omega
  | 1 =>
    cases m with
    | zero => exact ray_one_start.1
    | succ m => exact halve m 1 (h2 m)
  | 2 => exact h2 m
  | 3 =>
    unfold FibAt
    rw [loss_three,loss_three,loss_three]
    have f : fib (m+6) = fib (m+5) + fib (m+4) := fib.eq_3 (m+4)
    omega
  | 4 => exact h4 m
  | 5 => exact backward m 5 (by decide) (ray_loss m 6 (by decide))
  | j+6 => exact ray_loss m (j+6) (by omega)

/-- Signed, quadrupled discrepancy for a strict cutoff. -/
noncomputable def error (x : Nat) : Int := 3*(x : Int) - 4*(before x : Int)

theorem error_at (q : Nat) (hq : 2 ≤ q) :
    error (4*q) = 4*(losses q : Int)-4 := by
  have := count_loss q hq
  unfold error
  omega

/-- The same two-term relation works at every positive multiple of 64. -/
theorem universal (j : Nat) (hj : 0 < j) :
    error (256*j) = error (128*j) + error (64*j) := by
  have h := all_rays 0 j hj
  change losses (j*64)+1 = losses (j*32)+losses (j*16) at h
  rw [show 256*j=4*(j*64) by omega, show 128*j=4*(j*32) by omega,
      show 64*j=4*(j*16) by omega,error_at _ (by omega),error_at _ (by omega),
      error_at _ (by omega)]
  omega

theorem sharp_values :
    error 32 = 4 ∧ error 64 = 8 ∧ error 128 = 8 := by
  have a : losses 8 = 2 := first_pair 0
  have b : losses 16 = 3 := first_pair 1
  have c : losses 32 = 3 := first_pair 2
  have p := error_at 8 (by decide)
  have q := error_at 16 (by decide)
  have r := error_at 32 (by decide)
  rw [a] at p
  rw [b] at q
  rw [c] at r
  exact ⟨p,q,r⟩

theorem fails_at_32 : error 128 ≠ error 64 + error 32 := by
  obtain ⟨a,b,c⟩ := sharp_values
  omega

/-- Exact characterization among positive power-of-two strides. -/
theorem sharp_stride (d : Nat) :
    (∀ j : Nat, 0 < j → error (4*(2^d*j)) = error (2*(2^d*j)) + error (2^d*j)) ↔
    6 ≤ d := by
  constructor
  · intro h
    apply Classical.byContradiction; intro low
    have p := h (2^(5-d)) (Nat.pow_pos (by decide))
    rw [← Nat.pow_add,show d+(5-d)=5 by omega] at p
    exact fails_at_32 p
  · intro h j hj
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
    rw [hr,Nat.pow_add,Nat.mul_assoc]
    have p := universal (2^r*j) (Nat.mul_pos (Nat.pow_pos (by decide)) hj)
    rw [← Nat.mul_assoc 4,← Nat.mul_assoc 2 (2^6)]
    exact p

end GreedyFibonacci

#print axioms GreedyFibonacci.earliest
#print axioms GreedyFibonacci.avoids
#print axioms GreedyFibonacci.odd
#print axioms GreedyFibonacci.paired
#print axioms GreedyFibonacci.children
#print axioms GreedyFibonacci.seed_identity
#print axioms GreedyFibonacci.mass_fib
#print axioms GreedyFibonacci.oeis_A403651
#print axioms GreedyFibonacci.book_cutoff
#print axioms GreedyFibonacci.envelope
#print axioms GreedyFibonacci.universal
#print axioms GreedyFibonacci.sharp_values
#print axioms GreedyFibonacci.sharp_stride

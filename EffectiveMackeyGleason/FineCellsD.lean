import EffectiveMackeyGleason.FineCellsBase

namespace EffectiveMackeyGleason.FineGrid

set_option maxHeartbeats 40000000

theorem rows768to784 : Segment 768 784 :=
  (join (join (join (join (single (j:=768) ⟨fineDigits 768, by decide +kernel⟩)
    (single (j:=769) ⟨fineDigits 769, by decide +kernel⟩))
    (join (single (j:=770) ⟨fineDigits 770, by decide +kernel⟩)
    (single (j:=771) ⟨fineDigits 771, by decide +kernel⟩)))
    (join (join (single (j:=772) ⟨fineDigits 772, by decide +kernel⟩)
    (single (j:=773) ⟨fineDigits 773, by decide +kernel⟩))
    (join (single (j:=774) ⟨fineDigits 774, by decide +kernel⟩)
    (single (j:=775) ⟨fineDigits 775, by decide +kernel⟩))))
    (join (join (join (single (j:=776) ⟨fineDigits 776, by decide +kernel⟩)
    (single (j:=777) ⟨fineDigits 777, by decide +kernel⟩))
    (join (single (j:=778) ⟨fineDigits 778, by decide +kernel⟩)
    (single (j:=779) ⟨fineDigits 779, by decide +kernel⟩)))
    (join (join (single (j:=780) ⟨fineDigits 780, by decide +kernel⟩)
    (single (j:=781) ⟨fineDigits 781, by decide +kernel⟩))
    (join (single (j:=782) ⟨fineDigits 782, by decide +kernel⟩)
    (single (j:=783) ⟨fineDigits 783, by decide +kernel⟩)))))

theorem rows784to800 : Segment 784 800 :=
  (join (join (join (join (single (j:=784) ⟨fineDigits 784, by decide +kernel⟩)
    (single (j:=785) ⟨fineDigits 785, by decide +kernel⟩))
    (join (single (j:=786) ⟨fineDigits 786, by decide +kernel⟩)
    (single (j:=787) ⟨fineDigits 787, by decide +kernel⟩)))
    (join (join (single (j:=788) ⟨fineDigits 788, by decide +kernel⟩)
    (single (j:=789) ⟨fineDigits 789, by decide +kernel⟩))
    (join (single (j:=790) ⟨fineDigits 790, by decide +kernel⟩)
    (single (j:=791) ⟨fineDigits 791, by decide +kernel⟩))))
    (join (join (join (single (j:=792) ⟨fineDigits 792, by decide +kernel⟩)
    (single (j:=793) ⟨fineDigits 793, by decide +kernel⟩))
    (join (single (j:=794) ⟨fineDigits 794, by decide +kernel⟩)
    (single (j:=795) ⟨fineDigits 795, by decide +kernel⟩)))
    (join (join (single (j:=796) ⟨fineDigits 796, by decide +kernel⟩)
    (single (j:=797) ⟨fineDigits 797, by decide +kernel⟩))
    (join (single (j:=798) ⟨fineDigits 798, by decide +kernel⟩)
    (single (j:=799) ⟨fineDigits 799, by decide +kernel⟩)))))

theorem rows768to800 : Segment 768 800 :=
  (join rows768to784 rows784to800)

theorem rows800to816 : Segment 800 816 :=
  (join (join (join (join (single (j:=800) ⟨fineDigits 800, by decide +kernel⟩)
    (single (j:=801) ⟨fineDigits 801, by decide +kernel⟩))
    (join (single (j:=802) ⟨fineDigits 802, by decide +kernel⟩)
    (single (j:=803) ⟨fineDigits 803, by decide +kernel⟩)))
    (join (join (single (j:=804) ⟨fineDigits 804, by decide +kernel⟩)
    (single (j:=805) ⟨fineDigits 805, by decide +kernel⟩))
    (join (single (j:=806) ⟨fineDigits 806, by decide +kernel⟩)
    (single (j:=807) ⟨fineDigits 807, by decide +kernel⟩))))
    (join (join (join (single (j:=808) ⟨fineDigits 808, by decide +kernel⟩)
    (single (j:=809) ⟨fineDigits 809, by decide +kernel⟩))
    (join (single (j:=810) ⟨fineDigits 810, by decide +kernel⟩)
    (single (j:=811) ⟨fineDigits 811, by decide +kernel⟩)))
    (join (join (single (j:=812) ⟨fineDigits 812, by decide +kernel⟩)
    (single (j:=813) ⟨fineDigits 813, by decide +kernel⟩))
    (join (single (j:=814) ⟨fineDigits 814, by decide +kernel⟩)
    (single (j:=815) ⟨fineDigits 815, by decide +kernel⟩)))))

theorem rows816to832 : Segment 816 832 :=
  (join (join (join (join (single (j:=816) ⟨fineDigits 816, by decide +kernel⟩)
    (single (j:=817) ⟨fineDigits 817, by decide +kernel⟩))
    (join (single (j:=818) ⟨fineDigits 818, by decide +kernel⟩)
    (single (j:=819) ⟨fineDigits 819, by decide +kernel⟩)))
    (join (join (single (j:=820) ⟨fineDigits 820, by decide +kernel⟩)
    (single (j:=821) ⟨fineDigits 821, by decide +kernel⟩))
    (join (single (j:=822) ⟨fineDigits 822, by decide +kernel⟩)
    (single (j:=823) ⟨fineDigits 823, by decide +kernel⟩))))
    (join (join (join (single (j:=824) ⟨fineDigits 824, by decide +kernel⟩)
    (single (j:=825) ⟨fineDigits 825, by decide +kernel⟩))
    (join (single (j:=826) ⟨fineDigits 826, by decide +kernel⟩)
    (single (j:=827) ⟨fineDigits 827, by decide +kernel⟩)))
    (join (join (single (j:=828) ⟨fineDigits 828, by decide +kernel⟩)
    (single (j:=829) ⟨fineDigits 829, by decide +kernel⟩))
    (join (single (j:=830) ⟨fineDigits 830, by decide +kernel⟩)
    (single (j:=831) ⟨fineDigits 831, by decide +kernel⟩)))))

theorem rows800to832 : Segment 800 832 :=
  (join rows800to816 rows816to832)

theorem rows768to832 : Segment 768 832 :=
  (join rows768to800 rows800to832)

theorem rows832to848 : Segment 832 848 :=
  (join (join (join (join (single (j:=832) ⟨fineDigits 832, by decide +kernel⟩)
    (single (j:=833) ⟨fineDigits 833, by decide +kernel⟩))
    (join (single (j:=834) ⟨fineDigits 834, by decide +kernel⟩)
    (single (j:=835) ⟨fineDigits 835, by decide +kernel⟩)))
    (join (join (single (j:=836) ⟨fineDigits 836, by decide +kernel⟩)
    (single (j:=837) ⟨fineDigits 837, by decide +kernel⟩))
    (join (single (j:=838) ⟨fineDigits 838, by decide +kernel⟩)
    (single (j:=839) ⟨fineDigits 839, by decide +kernel⟩))))
    (join (join (join (single (j:=840) ⟨fineDigits 840, by decide +kernel⟩)
    (single (j:=841) ⟨fineDigits 841, by decide +kernel⟩))
    (join (single (j:=842) ⟨fineDigits 842, by decide +kernel⟩)
    (single (j:=843) ⟨fineDigits 843, by decide +kernel⟩)))
    (join (join (single (j:=844) ⟨fineDigits 844, by decide +kernel⟩)
    (single (j:=845) ⟨fineDigits 845, by decide +kernel⟩))
    (join (single (j:=846) ⟨fineDigits 846, by decide +kernel⟩)
    (single (j:=847) ⟨fineDigits 847, by decide +kernel⟩)))))

theorem rows848to864 : Segment 848 864 :=
  (join (join (join (join (single (j:=848) ⟨fineDigits 848, by decide +kernel⟩)
    (single (j:=849) ⟨fineDigits 849, by decide +kernel⟩))
    (join (single (j:=850) ⟨fineDigits 850, by decide +kernel⟩)
    (single (j:=851) ⟨fineDigits 851, by decide +kernel⟩)))
    (join (join (single (j:=852) ⟨fineDigits 852, by decide +kernel⟩)
    (single (j:=853) ⟨fineDigits 853, by decide +kernel⟩))
    (join (single (j:=854) ⟨fineDigits 854, by decide +kernel⟩)
    (single (j:=855) ⟨fineDigits 855, by decide +kernel⟩))))
    (join (join (join (single (j:=856) ⟨fineDigits 856, by decide +kernel⟩)
    (single (j:=857) ⟨fineDigits 857, by decide +kernel⟩))
    (join (single (j:=858) ⟨fineDigits 858, by decide +kernel⟩)
    (single (j:=859) ⟨fineDigits 859, by decide +kernel⟩)))
    (join (join (single (j:=860) ⟨fineDigits 860, by decide +kernel⟩)
    (single (j:=861) ⟨fineDigits 861, by decide +kernel⟩))
    (join (single (j:=862) ⟨fineDigits 862, by decide +kernel⟩)
    (single (j:=863) ⟨fineDigits 863, by decide +kernel⟩)))))

theorem rows832to864 : Segment 832 864 :=
  (join rows832to848 rows848to864)

theorem rows864to880 : Segment 864 880 :=
  (join (join (join (join (single (j:=864) ⟨fineDigits 864, by decide +kernel⟩)
    (single (j:=865) ⟨fineDigits 865, by decide +kernel⟩))
    (join (single (j:=866) ⟨fineDigits 866, by decide +kernel⟩)
    (single (j:=867) ⟨fineDigits 867, by decide +kernel⟩)))
    (join (join (single (j:=868) ⟨fineDigits 868, by decide +kernel⟩)
    (single (j:=869) ⟨fineDigits 869, by decide +kernel⟩))
    (join (single (j:=870) ⟨fineDigits 870, by decide +kernel⟩)
    (single (j:=871) ⟨fineDigits 871, by decide +kernel⟩))))
    (join (join (join (single (j:=872) ⟨fineDigits 872, by decide +kernel⟩)
    (single (j:=873) ⟨fineDigits 873, by decide +kernel⟩))
    (join (single (j:=874) ⟨fineDigits 874, by decide +kernel⟩)
    (single (j:=875) ⟨fineDigits 875, by decide +kernel⟩)))
    (join (join (single (j:=876) ⟨fineDigits 876, by decide +kernel⟩)
    (single (j:=877) ⟨fineDigits 877, by decide +kernel⟩))
    (join (single (j:=878) ⟨fineDigits 878, by decide +kernel⟩)
    (single (j:=879) ⟨fineDigits 879, by decide +kernel⟩)))))

theorem rows880to896 : Segment 880 896 :=
  (join (join (join (join (single (j:=880) ⟨fineDigits 880, by decide +kernel⟩)
    (single (j:=881) ⟨fineDigits 881, by decide +kernel⟩))
    (join (single (j:=882) ⟨fineDigits 882, by decide +kernel⟩)
    (single (j:=883) ⟨fineDigits 883, by decide +kernel⟩)))
    (join (join (single (j:=884) ⟨fineDigits 884, by decide +kernel⟩)
    (single (j:=885) ⟨fineDigits 885, by decide +kernel⟩))
    (join (single (j:=886) ⟨fineDigits 886, by decide +kernel⟩)
    (single (j:=887) ⟨fineDigits 887, by decide +kernel⟩))))
    (join (join (join (single (j:=888) ⟨fineDigits 888, by decide +kernel⟩)
    (single (j:=889) ⟨fineDigits 889, by decide +kernel⟩))
    (join (single (j:=890) ⟨fineDigits 890, by decide +kernel⟩)
    (single (j:=891) ⟨fineDigits 891, by decide +kernel⟩)))
    (join (join (single (j:=892) ⟨fineDigits 892, by decide +kernel⟩)
    (single (j:=893) ⟨fineDigits 893, by decide +kernel⟩))
    (join (single (j:=894) ⟨fineDigits 894, by decide +kernel⟩)
    (single (j:=895) ⟨fineDigits 895, by decide +kernel⟩)))))

theorem rows864to896 : Segment 864 896 :=
  (join rows864to880 rows880to896)

theorem rows832to896 : Segment 832 896 :=
  (join rows832to864 rows864to896)

theorem rows768to896 : Segment 768 896 :=
  (join rows768to832 rows832to896)

theorem rows896to912 : Segment 896 912 :=
  (join (join (join (join (single (j:=896) ⟨fineDigits 896, by decide +kernel⟩)
    (single (j:=897) ⟨fineDigits 897, by decide +kernel⟩))
    (join (single (j:=898) ⟨fineDigits 898, by decide +kernel⟩)
    (single (j:=899) ⟨fineDigits 899, by decide +kernel⟩)))
    (join (join (single (j:=900) ⟨fineDigits 900, by decide +kernel⟩)
    (single (j:=901) ⟨fineDigits 901, by decide +kernel⟩))
    (join (single (j:=902) ⟨fineDigits 902, by decide +kernel⟩)
    (single (j:=903) ⟨fineDigits 903, by decide +kernel⟩))))
    (join (join (join (single (j:=904) ⟨fineDigits 904, by decide +kernel⟩)
    (single (j:=905) ⟨fineDigits 905, by decide +kernel⟩))
    (join (single (j:=906) ⟨fineDigits 906, by decide +kernel⟩)
    (single (j:=907) ⟨fineDigits 907, by decide +kernel⟩)))
    (join (join (single (j:=908) ⟨fineDigits 908, by decide +kernel⟩)
    (single (j:=909) ⟨fineDigits 909, by decide +kernel⟩))
    (join (single (j:=910) ⟨fineDigits 910, by decide +kernel⟩)
    (single (j:=911) ⟨fineDigits 911, by decide +kernel⟩)))))

theorem rows912to928 : Segment 912 928 :=
  (join (join (join (join (single (j:=912) ⟨fineDigits 912, by decide +kernel⟩)
    (single (j:=913) ⟨fineDigits 913, by decide +kernel⟩))
    (join (single (j:=914) ⟨fineDigits 914, by decide +kernel⟩)
    (single (j:=915) ⟨fineDigits 915, by decide +kernel⟩)))
    (join (join (single (j:=916) ⟨fineDigits 916, by decide +kernel⟩)
    (single (j:=917) ⟨fineDigits 917, by decide +kernel⟩))
    (join (single (j:=918) ⟨fineDigits 918, by decide +kernel⟩)
    (single (j:=919) ⟨fineDigits 919, by decide +kernel⟩))))
    (join (join (join (single (j:=920) ⟨fineDigits 920, by decide +kernel⟩)
    (single (j:=921) ⟨fineDigits 921, by decide +kernel⟩))
    (join (single (j:=922) ⟨fineDigits 922, by decide +kernel⟩)
    (single (j:=923) ⟨fineDigits 923, by decide +kernel⟩)))
    (join (join (single (j:=924) ⟨fineDigits 924, by decide +kernel⟩)
    (single (j:=925) ⟨fineDigits 925, by decide +kernel⟩))
    (join (single (j:=926) ⟨fineDigits 926, by decide +kernel⟩)
    (single (j:=927) ⟨fineDigits 927, by decide +kernel⟩)))))

theorem rows896to928 : Segment 896 928 :=
  (join rows896to912 rows912to928)

theorem rows928to944 : Segment 928 944 :=
  (join (join (join (join (single (j:=928) ⟨fineDigits 928, by decide +kernel⟩)
    (single (j:=929) ⟨fineDigits 929, by decide +kernel⟩))
    (join (single (j:=930) ⟨fineDigits 930, by decide +kernel⟩)
    (single (j:=931) ⟨fineDigits 931, by decide +kernel⟩)))
    (join (join (single (j:=932) ⟨fineDigits 932, by decide +kernel⟩)
    (single (j:=933) ⟨fineDigits 933, by decide +kernel⟩))
    (join (single (j:=934) ⟨fineDigits 934, by decide +kernel⟩)
    (single (j:=935) ⟨fineDigits 935, by decide +kernel⟩))))
    (join (join (join (single (j:=936) ⟨fineDigits 936, by decide +kernel⟩)
    (single (j:=937) ⟨fineDigits 937, by decide +kernel⟩))
    (join (single (j:=938) ⟨fineDigits 938, by decide +kernel⟩)
    (single (j:=939) ⟨fineDigits 939, by decide +kernel⟩)))
    (join (join (single (j:=940) ⟨fineDigits 940, by decide +kernel⟩)
    (single (j:=941) ⟨fineDigits 941, by decide +kernel⟩))
    (join (single (j:=942) ⟨fineDigits 942, by decide +kernel⟩)
    (single (j:=943) ⟨fineDigits 943, by decide +kernel⟩)))))

theorem rows944to960 : Segment 944 960 :=
  (join (join (join (join (single (j:=944) ⟨fineDigits 944, by decide +kernel⟩)
    (single (j:=945) ⟨fineDigits 945, by decide +kernel⟩))
    (join (single (j:=946) ⟨fineDigits 946, by decide +kernel⟩)
    (single (j:=947) ⟨fineDigits 947, by decide +kernel⟩)))
    (join (join (single (j:=948) ⟨fineDigits 948, by decide +kernel⟩)
    (single (j:=949) ⟨fineDigits 949, by decide +kernel⟩))
    (join (single (j:=950) ⟨fineDigits 950, by decide +kernel⟩)
    (single (j:=951) ⟨fineDigits 951, by decide +kernel⟩))))
    (join (join (join (single (j:=952) ⟨fineDigits 952, by decide +kernel⟩)
    (single (j:=953) ⟨fineDigits 953, by decide +kernel⟩))
    (join (single (j:=954) ⟨fineDigits 954, by decide +kernel⟩)
    (single (j:=955) ⟨fineDigits 955, by decide +kernel⟩)))
    (join (join (single (j:=956) ⟨fineDigits 956, by decide +kernel⟩)
    (single (j:=957) ⟨fineDigits 957, by decide +kernel⟩))
    (join (single (j:=958) ⟨fineDigits 958, by decide +kernel⟩)
    (single (j:=959) ⟨fineDigits 959, by decide +kernel⟩)))))

theorem rows928to960 : Segment 928 960 :=
  (join rows928to944 rows944to960)

theorem rows896to960 : Segment 896 960 :=
  (join rows896to928 rows928to960)

theorem rows960to976 : Segment 960 976 :=
  (join (join (join (join (single (j:=960) ⟨fineDigits 960, by decide +kernel⟩)
    (single (j:=961) ⟨fineDigits 961, by decide +kernel⟩))
    (join (single (j:=962) ⟨fineDigits 962, by decide +kernel⟩)
    (single (j:=963) ⟨fineDigits 963, by decide +kernel⟩)))
    (join (join (single (j:=964) ⟨fineDigits 964, by decide +kernel⟩)
    (single (j:=965) ⟨fineDigits 965, by decide +kernel⟩))
    (join (single (j:=966) ⟨fineDigits 966, by decide +kernel⟩)
    (single (j:=967) ⟨fineDigits 967, by decide +kernel⟩))))
    (join (join (join (single (j:=968) ⟨fineDigits 968, by decide +kernel⟩)
    (single (j:=969) ⟨fineDigits 969, by decide +kernel⟩))
    (join (single (j:=970) ⟨fineDigits 970, by decide +kernel⟩)
    (single (j:=971) ⟨fineDigits 971, by decide +kernel⟩)))
    (join (join (single (j:=972) ⟨fineDigits 972, by decide +kernel⟩)
    (single (j:=973) ⟨fineDigits 973, by decide +kernel⟩))
    (join (single (j:=974) ⟨fineDigits 974, by decide +kernel⟩)
    (single (j:=975) ⟨fineDigits 975, by decide +kernel⟩)))))

theorem rows976to992 : Segment 976 992 :=
  (join (join (join (join (single (j:=976) ⟨fineDigits 976, by decide +kernel⟩)
    (single (j:=977) ⟨fineDigits 977, by decide +kernel⟩))
    (join (single (j:=978) ⟨fineDigits 978, by decide +kernel⟩)
    (single (j:=979) ⟨fineDigits 979, by decide +kernel⟩)))
    (join (join (single (j:=980) ⟨fineDigits 980, by decide +kernel⟩)
    (single (j:=981) ⟨fineDigits 981, by decide +kernel⟩))
    (join (single (j:=982) ⟨fineDigits 982, by decide +kernel⟩)
    (single (j:=983) ⟨fineDigits 983, by decide +kernel⟩))))
    (join (join (join (single (j:=984) ⟨fineDigits 984, by decide +kernel⟩)
    (single (j:=985) ⟨fineDigits 985, by decide +kernel⟩))
    (join (single (j:=986) ⟨fineDigits 986, by decide +kernel⟩)
    (single (j:=987) ⟨fineDigits 987, by decide +kernel⟩)))
    (join (join (single (j:=988) ⟨fineDigits 988, by decide +kernel⟩)
    (single (j:=989) ⟨fineDigits 989, by decide +kernel⟩))
    (join (single (j:=990) ⟨fineDigits 990, by decide +kernel⟩)
    (single (j:=991) ⟨fineDigits 991, by decide +kernel⟩)))))

theorem rows960to992 : Segment 960 992 :=
  (join rows960to976 rows976to992)

theorem rows992to1008 : Segment 992 1008 :=
  (join (join (join (join (single (j:=992) ⟨fineDigits 992, by decide +kernel⟩)
    (single (j:=993) ⟨fineDigits 993, by decide +kernel⟩))
    (join (single (j:=994) ⟨fineDigits 994, by decide +kernel⟩)
    (single (j:=995) ⟨fineDigits 995, by decide +kernel⟩)))
    (join (join (single (j:=996) ⟨fineDigits 996, by decide +kernel⟩)
    (single (j:=997) ⟨fineDigits 997, by decide +kernel⟩))
    (join (single (j:=998) ⟨fineDigits 998, by decide +kernel⟩)
    (single (j:=999) ⟨fineDigits 999, by decide +kernel⟩))))
    (join (join (join (single (j:=1000) ⟨fineDigits 1000, by decide +kernel⟩)
    (single (j:=1001) ⟨fineDigits 1001, by decide +kernel⟩))
    (join (single (j:=1002) ⟨fineDigits 1002, by decide +kernel⟩)
    (single (j:=1003) ⟨fineDigits 1003, by decide +kernel⟩)))
    (join (join (single (j:=1004) ⟨fineDigits 1004, by decide +kernel⟩)
    (single (j:=1005) ⟨fineDigits 1005, by decide +kernel⟩))
    (join (single (j:=1006) ⟨fineDigits 1006, by decide +kernel⟩)
    (single (j:=1007) ⟨fineDigits 1007, by decide +kernel⟩)))))

theorem rows1008to1024 : Segment 1008 1024 :=
  (join (join (join (join (single (j:=1008) ⟨fineDigits 1008, by decide +kernel⟩)
    (single (j:=1009) ⟨fineDigits 1009, by decide +kernel⟩))
    (join (single (j:=1010) ⟨fineDigits 1010, by decide +kernel⟩)
    (single (j:=1011) ⟨fineDigits 1011, by decide +kernel⟩)))
    (join (join (single (j:=1012) ⟨fineDigits 1012, by decide +kernel⟩)
    (single (j:=1013) ⟨fineDigits 1013, by decide +kernel⟩))
    (join (single (j:=1014) ⟨fineDigits 1014, by decide +kernel⟩)
    (single (j:=1015) ⟨fineDigits 1015, by decide +kernel⟩))))
    (join (join (join (single (j:=1016) ⟨fineDigits 1016, by decide +kernel⟩)
    (single (j:=1017) ⟨fineDigits 1017, by decide +kernel⟩))
    (join (single (j:=1018) ⟨fineDigits 1018, by decide +kernel⟩)
    (single (j:=1019) ⟨fineDigits 1019, by decide +kernel⟩)))
    (join (join (single (j:=1020) ⟨fineDigits 1020, by decide +kernel⟩)
    (single (j:=1021) ⟨fineDigits 1021, by decide +kernel⟩))
    (join (single (j:=1022) ⟨fineDigits 1022, by decide +kernel⟩)
    (single (j:=1023) ⟨fineDigits 1023, by decide +kernel⟩)))))

theorem rows992to1024 : Segment 992 1024 :=
  (join rows992to1008 rows1008to1024)

theorem rows960to1024 : Segment 960 1024 :=
  (join rows960to992 rows992to1024)

theorem rows896to1024 : Segment 896 1024 :=
  (join rows896to960 rows960to1024)

theorem rows768to1024 : Segment 768 1024 :=
  (join rows768to896 rows896to1024)

end EffectiveMackeyGleason.FineGrid

# Lower bounds for graphs with no triangles or four-cycles

The eight graphs below improve the strongest published counts located by 3 to 7 edges. At 140 vertices the new count is **742**. The two published tables give 734 and 735. Keeping any 140 vertices of the published 145-vertex graph gives at most 740 edges.

## Main results

The first two source columns give the lower bounds from Bong and Goedgebeur et al. The published column takes the largest count found at that order, including Pullagurla's 712 at 137 vertices. Gain is measured against that column. The deletion column gives the exact maximum within the single 145-vertex graph.

| Vertices | Bong | Goedgebeur et al. | Published | Deletion | New | Gain |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 137 | 708 | 711 | 712 | 713 | **715** | +3 |
| 138 | 717 | 719 | 719 | 722 | **724** | +5 |
| 139 | 725 | 727 | 727 | 731 | **733** | +6 |
| 140 | 734 | 735 | 735 | 740 | **742** | +7 |
| 141 | 743 | 743 | 743 | 749 | **750** | +7 |
| 142 | 752 | 752 | 752 | 757 | **759** | +7 |
| 143 | 761 | 760 | 761 | 766 | **767** | +6 |
| 144 | 770 | 769 | 770 | 775 | **776** | +6 |

The [source review](REPORT.md) covers the entries located through 27 December 2026. The graph proofs establish lower bounds. They leave open whether a larger graph on the same number of vertices exists, or whether another source already gives the same count.

## Further table updates

The 23 counts below also exceed the published numbers located at their respective orders. Each count can be reproduced from an existing graph by the operation shown. These rows are listed separately because that derivation gives the same bound without the field construction.

| Vertices | Bong | Goedgebeur et al. | Published | Certified | Gain | Other construction |
| ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| 146 | 788 | 786 | 788 | 793 | +5 | Extend 145 |
| 147 | 797 | 795 | 797 | 802 | +5 | Extend 145 |
| 148 | 806 | 804 | 806 | 811 | +5 | Extend 145 |
| 149 | 815 | 813 | 815 | 820 | +5 | Extend 145 |
| 150 | 825 | 822 | 825 | 829 | +4 | Extend 145 |
| 151 | 834 | 831 | 834 | 838 | +4 | Delete from 163 |
| 152 | 843 | 841 | 843 | 847 | +4 | Delete from 163 |
| 153 | 853 | 850 | 853 | 856 | +3 | Delete from 163 |
| 154 | 863 | 860 | 863 | 866 | +3 | Delete from 163 |
| 155 | 872 | 869 | 872 | 875 | +3 | Delete from 163 |
| 156 | 882 | 879 | 882 | 885 | +3 | Delete from 163 |
| 157 | 892 | 889 | 892 | 894 | +2 | Delete from 163 |
| 158 | 902 | 899 | 902 | 904 | +2 | Delete from 163 |
| 159 | 912 | 909 | 912 | 914 | +2 | Delete from 163 |
| 160 | 923 | 920 | 923 | 924 | +1 | Delete from 163 |
| 164 | 951 | 940 | 951 | 953 | +2 | Extend 163 |
| 165 | 954 | 946 | 954 | 957 | +3 | Extend 163 |
| 166 | 957 | 953 | 957 | 961 | +4 | Extend 163 |
| 167 | 961 | 958 | 961 | 966 | +5 | Extend 163 |
| 168 | 964 | 965 | 965 | 970 | +5 | Extend 163 |
| 169 | 968 | 971 | 971 | 975 | +4 | Extend 163 |
| 170 | 972 | 978 | 978 | 980 | +2 | Extend 163 |
| 171 | 975 | 984 | 984 | 985 | +1 | Extend 163 |

The comparison counts refer to edges. Equal counts do not establish that the graphs are isomorphic. The [edge lists](data/edges.txt) give one certified example per order.
